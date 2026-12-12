module
public import SolvedProblems.WitsenhausenSelection
public import SolvedProblems.WitsenhausenFinite

/-! Section 5 cost arithmetic with actual Gaussian costs. Scoring accuracy
and coverage remain explicit proof obligations on the finite lists. -/
@[expose] public section
namespace Witsenhausen
open Filter Topology MeasureTheory Set

def height (B n : ℕ) := n + 1 + B + 10
def tauQ (B n : ℕ) := (1/2 : ℚ) ^ (height B n ^ 2)
noncomputable def tau (B n : ℕ) := (tauQ B n : ℝ)
noncomputable def radius (B n : ℕ) := 32 * (B:ℝ)^2 * height B n

theorem tau_eq (B n : ℕ) : tau B n = (1/2 : ℝ) ^ (height B n ^ 2) := by
  simp [tau,tauQ]

theorem tau_pos (B n : ℕ) : 0 < tau B n := by rw [tau_eq]; positivity

theorem tau_le (B n : ℕ) : tau B n ≤ 1/2 := by
  rw [tau_eq]
  simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 1 ≤ height B n ^ 2 by unfold height; nlinarith [Nat.zero_le n,Nat.zero_le B,Nat.zero_le (n*B)])

theorem tau_half (B n : ℕ) : tau B (n+1) ≤ tau B n * (1/2) := by
  rw [tau_eq,tau_eq,← pow_succ]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold height
  nlinarith [Nat.zero_le n,Nat.zero_le B]

theorem tau_zero (B : ℕ) : Tendsto (tau B) atTop (𝓝 0) := by
  simp_rw [funext (tau_eq B)]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
    (tendsto_atTop_mono (fun n => show n ≤ height B n ^ 2 by unfold height; nlinarith [Nat.zero_le n,Nat.zero_le B,Nat.zero_le (n*B)]) tendsto_id)

theorem tau_pow (B n : ℕ) {k l : ℕ} (h : k ≤ l) : tau B n ^ l ≤ tau B n ^ k :=
  pow_le_pow_of_le_one (tau_pos _ _).le ((tau_le _ _).trans (by norm_num)) h

theorem scale (B n : ℕ) :
    3*tau B n^16 ≤ tau B n^12 ∧ 2*tau B n^60 ≤ tau B n^48 := by
  have h := pow_le_pow_left₀ (tau_pos B n).le (tau_le B n) 4
  constructor
  · rw [show 16 = 12+4 by rfl,pow_add]
    linarith [show 0 ≤ tau B n^12 by positivity, mul_le_mul_of_nonneg_left h (show 0 ≤ tau B n^12 by positivity)]
  · have h' := (tau_pow B n (show 4 ≤ 12 by decide)).trans h
    rw [show 60 = 48+12 by rfl,pow_add]
    linarith [show 0 ≤ tau B n^48 by positivity, mul_le_mul_of_nonneg_left h' (show 0 ≤ tau B n^48 by positivity)]

theorem radius_mono (B : ℕ) : Monotone (radius B) := by
  intro i j h
  unfold radius height
  gcongr

theorem radius_top {B : ℕ} (hB : 0 < B) : Tendsto (radius B) atTop atTop :=
  Tendsto.const_mul_atTop (by positivity : 0 < 32*(B:ℝ)^2)
    (tendsto_atTop_mono (fun i => show (i:ℝ) ≤ height B i by
      exact_mod_cast (show i ≤ height B i by unfold height; omega)) tendsto_natCast_atTop_atTop)

structure Lists where
  words : ℕ → Finset ℕ
  live : ∀ n, (words n).Nonempty
  score : ℕ → ℕ → ℚ
  linked : ℕ → ℕ → ℕ → Bool

namespace Lists
variable (L : Lists)

def v (n : ℕ) := ((L.words n).image (L.score n)).min' ((L.live n).image _)

def tree (B : ℕ) : Tree :=
  ⟨fun n => (L.words n).filter fun i => L.score n i ≤ L.v n + tauQ B n ^ 12,
    fun n i j => decide (i ∈ L.words n ∧ j ∈ L.words (n+1)) && L.linked n i j⟩

theorem v_le {n i : ℕ} (hi : i ∈ L.words n) : L.v n ≤ L.score n i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)

theorem attained (n : ℕ) : ∃ i ∈ L.words n, L.score n i = L.v n :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

end Lists
noncomputable section
def risk (lam σ : ℝ) (B : ℕ) (n : ℕ) (a : ℝ → ℝ) :=
  (reduced lam σ (encode (radius B n) a)).toReal

/-- Obligations from §3 (word tests and near-minimal cost), §4 (scoring)
and the decision of the edge test. The input is independent of an optimum. -/
structure Accurate (lam σ : ℝ) (B : ℕ) (C : ℝ) (L : Lists) (A : ℕ → ℕ → ℝ → ℝ) : Prop where
  pos : 0 < B
  mono : ∀ n i, i ∈ L.words n → MonotoneOn (A n i) (Icc (-radius B n) (radius B n))
  test : ∀ n i, i ∈ L.words n → ∀ t ∈ Icc (-radius B n) (radius B n),
    growth B C t (A n i t)
  score : ∀ n i, i ∈ L.words n →
    |(L.score n i : ℝ) - risk lam σ B n (A n i)| ≤ tau B n ^ 16
  cover : ∀ n, ∃ i ∈ L.words n, risk lam σ B n (A n i) ≤ (value lam σ).toReal + tau B n ^ 26
  edge : ∀ n i j, i ∈ L.words n → j ∈ L.words (n+1) → (L.linked n i j = true ↔
    ∀ t ∈ Icc (-radius B n) (radius B n), dist (A n i t) (A (n+1) j t) ≤ tau B n ^ 48)

theorem risk_ge (lam σ : ℝ) (B n : ℕ) (a : ℝ → ℝ) :
    (value lam σ).toReal ≤ risk lam σ B n a :=
  ENNReal.toReal_mono (encoder_finite lam σ _ (by unfold radius; positivity) a)
    (value_le lam σ (encode_mono _ _).measurable)

namespace Accurate
variable {lam σ : ℝ} {B : ℕ} {C : ℝ} {L : Lists} {A : ℕ → ℕ → ℝ → ℝ}
    (h : Accurate lam σ B C L A)
include h

theorem certificate (n : ℕ) :
    (L.v n : ℝ) - 2*tau B n^16 ≤ (value lam σ).toReal ∧
    (value lam σ).toReal ≤ (L.v n : ℝ) + tau B n^16 := by
  constructor
  · obtain ⟨i,hi,hc⟩ := h.cover n
    have hv : (L.v n : ℝ) ≤ L.score n i := by exact_mod_cast L.v_le hi
    linarith [(abs_le.mp (h.score n i hi)).2, tau_pow B n (show 16 ≤ 26 by decide)]
  · obtain ⟨i,hi,he⟩ := L.attained n
    have hu := (abs_le.mp (h.score n i hi)).1
    rw [he] at hu
    linarith [risk_ge lam σ B n (A n i)]

theorem value_error (n : ℕ) :
    |(value lam σ).toReal - (L.v n : ℝ)| ≤ 2*((1/2 : ℝ)^((n+1+B+10)^2))^16 := by
  rw [← show tau B n = (1/2 : ℝ)^((n+1+B+10)^2) from tau_eq B n]
  obtain ⟨hl,hu⟩ := h.certificate n
  exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ tau B n ^ 16 by positivity]⟩

theorem retained {n i : ℕ} (hi : i ∈ L.words n)
    (hc : risk lam σ B n (A n i) ≤ (value lam σ).toReal + tau B n^26) :
    i ∈ (L.tree B).nodes n := by
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  have hu : (L.score n i : ℝ) ≤ (L.v n : ℝ) + (tauQ B n : ℝ)^12 := by
    change (L.score n i : ℝ) ≤ (L.v n : ℝ) + tau B n^12
    linarith [(h.certificate n).2,(abs_le.mp (h.score n i hi)).2,
      (scale B n).1,tau_pow B n (show 16 ≤ 26 by decide)]
  exact_mod_cast hu

theorem near {n i : ℕ} (hi : i ∈ (L.tree B).nodes n) :
    risk lam σ B n (A n i) ≤ (value lam σ).toReal + 2*tau B n^12 := by
  obtain ⟨hw,hs⟩ := Finset.mem_filter.mp hi
  have he : (L.score n i : ℝ) ≤ (L.v n : ℝ) + (tauQ B n : ℝ)^12 := by exact_mod_cast hs
  change (L.score n i : ℝ) ≤ (L.v n : ℝ) + tau B n^12 at he
  linarith [(h.certificate n).1,(abs_le.mp (h.score n i hw)).1,(scale B n).1]

end Accurate
end
end Witsenhausen

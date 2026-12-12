module
public import SolvedProblems.WitsenhausenWord

/-! The tilt budget and the retention tests of §3. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Set

def M (B n : ℕ) := 256*rNat B n^2
def K (B n : ℕ) := 16*(32*(B:ℝ)^4)*radius B n
def eta (B n : ℕ) := tau B n ^ 64
def window (B n : ℕ) := Icc (-radius B n) (radius B n)

def Coefficients (B n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ j, OnGrid (mesh B n) (a j) ∧ |a j| ≤ (2:ℝ)^(64*rNat B n^2)

def Admissible (B n : ℕ) (A : ℝ → ℝ) : Prop :=
  ∃ a, Coefficients B n a ∧ ∃ k ≤ M B n, ∃ p,
    Word (realPoly (D B n+1) a) (mesh B n) (eta B n) (K B n) 0 k (-1) 1 p ∧
    A = (fun t => p (t/radius B n)) ∧ MonotoneOn A (window B n) ∧
    ∀ t ∈ window B n, |A t| ≤ K B n ∧
      t*A t ≥ t^2/(2*B)-32*(B:ℝ)^4-|t|

theorem tilt_budget (B n : ℕ) :
    tau B n^120 + mesh B n + 2*radius B n^12*mesh B n ≤ eta B n := by
  let t := tau B n
  let R := radius B n
  have ht : 0 < t := tau_pos _ _
  have hr : 0 ≤ R := by unfold R radius; positivity
  have hr' : (R*t)^12 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hr ht.le) (radius_scale B n) 12
  have h₀ : R^12 * mesh B n ≤ t^120 := by
    calc
      _ = (R*t)^12*t^244 := by unfold mesh R t; ring
      _ ≤ t^244 := mul_le_of_le_one_left (by positivity) hr'
      _ ≤ _ := tau_pow _ _ (by decide)
  have h₁ : t^56 ≤ 1/4 := (tau_pow B n (show 1 ≤ 56 by decide)).trans (by
    rw [pow_one]; exact tau_small _ _)
  have h₂ : mesh B n ≤ t^120 := tau_pow _ _ (by decide)
  change t^120 + _ + 2*R^12*_ ≤ t^64
  calc
    _ ≤ 4*t^120 := by linarith
    _ = 4*t^56*t^64 := by ring
    _ ≤ t^64 := mul_le_of_le_one_left (by positivity) (by linarith)

theorem word_budget {B n k : ℕ} (hk : k ≤ M B n) :
    (4*(k:ℝ)+2)*eta B n ≤ tau B n ^ 60 := by
  let t := tau B n
  have ht : 0 < t := tau_pos _ _
  have ht' : t ≤ 1/4 := tau_small _ _
  have hk' : (k:ℝ) ≤ 2*(D B n:ℝ) := by
    exact_mod_cast (show k ≤ 2*D B n by unfold M at hk; unfold D; omega)
  have hb : (4*(k:ℝ)+2)*t ≤ 10 := by
    have := degree_scale B n
    change _ * t ≤ _ at this
    nlinarith
  have h3 : t^3 ≤ (1/4:ℝ)^3 := pow_le_pow_left₀ ht.le ht' _
  calc
    _ = ((4*(k:ℝ)+2)*t)*t^3*t^60 := by unfold eta t; ring
    _ ≤ t^60 := mul_le_of_le_one_left (by positivity) (by
      have he := mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le 3)
      linarith)

variable {lam σ : ℝ} {B : ℕ} {f g b A : ℝ → ℝ}

theorem size_room (h : ParameterBox lam σ B) (n : ℕ) :
    9*(32*(B:ℝ)^4)*radius B n + 1 ≤ K B n := by
  have h64 := (radius_large h (radius_bounds h n).1).1
  have h₁ : (1:ℝ) ≤ (B:ℝ)^4 := one_le_pow₀ (by linarith [h.size])
  unfold K
  nlinarith

theorem retained (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) (ha : ∀ t ∈ window B n, dist (A t) (b t) ≤ tau B n^60) :
    ∀ t ∈ window B n, |A t| ≤ K B n ∧ t*A t ≥ t^2/(2*B)-32*(B:ℝ)^4-|t| := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := threshold_growth h hf hg opt hu
  have hb := h₁ _ (radius_bounds h n).1 t (abs_le.mpr ht)
  have hd : |A t - b t| ≤ 1 := by
    rw [←Real.dist_eq]
    exact (ha t ht).trans (pow_le_one₀ (tau_pos _ _).le (by linarith [tau_le B n]))
  constructor
  · have hA := abs_sub_le (A t) (b t) 0
    simp only [sub_zero] at hA
    linarith [size_room h n]
  have hA : |t*(A t-b t)| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hd
  linarith [(abs_le.mp hA).1,h₂ t]

end Witsenhausen.Grid

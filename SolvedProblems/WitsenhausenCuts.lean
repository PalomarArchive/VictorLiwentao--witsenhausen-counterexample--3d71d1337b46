module
public import SolvedProblems.WitsenhausenContactSlope

/-! Grid cuts, scaling the partition and a Lipschitz bound across all pieces. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Complex Metric Finset

open Set

def cut (δ x : ℝ) := δ * ⌊x/δ⌋
def OnGrid (δ x : ℝ) := ∃ m : ℤ, x = δ*m

theorem cut_grid (δ x : ℝ) : OnGrid δ (cut δ x) := ⟨_,rfl⟩

theorem cut_bound {δ : ℝ} (hp : 0 < δ) (x : ℝ) : cut δ x ≤ x ∧ x ≤ cut δ x + δ := by
  have hl := (le_div_iff₀' hp).mp (Int.floor_le (x/δ))
  have hu := (div_lt_iff₀' hp).mp (Int.lt_floor_add_one (x/δ))
  exact ⟨hl,by unfold cut; linarith⟩

theorem cut_mono {δ : ℝ} (hp : 0 < δ) : Monotone (cut δ) := by
  intro x y h
  unfold cut
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (Int.floor_mono
    (div_le_div_of_nonneg_right h hp.le))) hp.le

theorem cut_fix {δ x : ℝ} (hp : 0 < δ) (hx : OnGrid δ x) : cut δ x = x := by
  obtain ⟨m,rfl⟩ := hx
  rw [cut,mul_div_cancel_left₀ _ hp.ne',Int.floor_intCast]

theorem endpoints (B n : ℕ) : cut (mesh B n) (-1) = -1 ∧ cut (mesh B n) 1 = 1 := by
  have hp : 0 < mesh B n := pow_pos (tau_pos _ _) _
  have h : OnGrid (mesh B n) 1 := by
    refine ⟨(2:ℤ)^(height B n ^ 2 * 256),?_⟩
    rw [mesh,tau_eq,←pow_mul,div_pow,one_pow]
    push_cast
    field_simp
  refine ⟨cut_fix hp ?_,cut_fix hp h⟩
  obtain ⟨m,hm⟩ := h
  exact ⟨-m,by rw [Int.cast_neg,mul_neg,←hm]⟩

variable {b U : ℝ → ℝ} {x y R L : ℝ} {m : ℕ}

theorem ordered (p : Pieces b U x y m) : x ≤ y := by
  induction p with
  | empty => exact le_rfl
  | single h _ => exact h.le
  | join _ _ hl hr => exact hl.trans hr

theorem rescale (p : Pieces b U x y m) (hr : 0 < R) :
    Pieces (fun t => b (R*t)) (fun t => U (R*t)) (x/R) (y/R) m := by
  induction p with
  | empty => exact .empty _
  | @single x y h he =>
    refine .single (div_lt_div_of_pos_right h hr) ?_
    have hmem (t) (ht : t ∈ Icc (x/R) (y/R)) : R*t ∈ Icc x y :=
      ⟨(div_le_iff₀' hr).mp ht.1,(le_div_iff₀' hr).mp ht.2⟩
    rcases he with e|⟨c,e⟩
    · exact .inl fun t ht => e (hmem t ht)
    exact .inr ⟨c,fun t ht => e (hmem t ht)⟩
  | join _ _ hl hr => exact .join hl hr

theorem Lip.glue {z : ℝ} (hl : Lip b L x y) (hr : Lip b L y z) : Lip b L x z := by
  suffices hh : ∀ a ∈ Icc x z, ∀ c ∈ Icc x z, a ≤ c → |b a-b c| ≤ L*|a-c| by
    intro a ha c hc
    rcases le_total a c with h|h
    · exact hh a ha c hc h
    simpa only [abs_sub_comm (b c) (b a),abs_sub_comm c a] using hh c hc a ha h
  intro a ha c hc hac
  by_cases h : c ≤ y
  · exact hl a ⟨ha.1,hac.trans h⟩ c ⟨hc.1,h⟩
  by_cases g : y ≤ a
  · exact hr a ⟨g,ha.2⟩ c ⟨g.trans hac,hc.2⟩
  have h₁ := hl a ⟨ha.1,le_of_not_ge g⟩ y ⟨ha.1.trans (le_of_not_ge g),le_rfl⟩
  have h₂ := hr y ⟨le_rfl,(le_of_not_ge h).trans hc.2⟩ c ⟨le_of_not_ge h,hc.2⟩
  apply (abs_sub_le (b a) (b y) (b c)).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hac)]
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge g))] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at h₂
  linarith

theorem lip_pieces (p : Pieces b U x y m) (hp : 0 ≤ L)
    (hu : Lip U L (-1) 1) (hx : -1 ≤ x) (hy : y ≤ 1) : Lip b L x y := by
  induction p with
  | empty =>
    intro a ha c hc
    simp only [Set.Icc_self,Set.mem_singleton_iff] at ha hc
    simp [ha,hc]
  | single h he =>
    intro a ha c hc
    rcases he with e|⟨r,e⟩
    · rw [e ha,e hc]
      exact hu a ⟨hx.trans ha.1,ha.2.trans hy⟩ c ⟨hx.trans hc.1,hc.2.trans hy⟩
    rw [e ha,e hc,sub_self,abs_zero]
    exact mul_nonneg hp (abs_nonneg _)
  | join left right hl hr =>
    exact (hl hx ((ordered right).trans hy)).glue (hr (hx.trans (ordered left)) hy)

end Witsenhausen.Grid

module
public import SolvedProblems.WitsenhausenRationalScore

/-! The specified score as a rational number. Construction by uniqueness
of a rational value does not give a running-time estimate. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid
variable {lam σ : ℝ} {B : ℕ}

theorem parameter_box_exists (hl : 0 < lam) (hs : 0 < σ) :
    ∃ B : ℕ, ParameterBox lam σ B := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (max 2 (max lam σ)) (max lam⁻¹ σ⁻¹))
  simp only [max_lt_iff] at hb
  exact ⟨b,hb.1.1.le,by simpa using inv_anti₀ (by positivity : 0 < lam⁻¹) hb.2.1.le,
    hb.1.2.1.le,by simpa using inv_anti₀ (by positivity : 0 < σ⁻¹) hb.2.2.le,hb.1.2.2.le⟩

structure Inputs (lam σ : ℝ) (B : ℕ) where
  l : ℕ → ℚ
  s : ℕ → ℚ
  c : ℕ → ℚ
  hl : ∀ n, |(l n:ℝ)-lam| ≤ tau B n^32
  hs : ∀ n, |(s n:ℝ)-σ| ≤ tau B n^32
  hc : ∀ n, |(c n:ℝ)-constant| ≤ rho (width B n)

theorem approximate (x ε : ℝ) (he : 0 < ε) :
    ∃ q : ℚ, |(q:ℝ)-x| ≤ ε ∧ (RatVal x → (q:ℝ) = x) := by
  by_cases h : RatVal x
  · obtain ⟨q,rfl⟩ := h
    exact ⟨q,by rw [sub_self,abs_zero]; exact he.le,fun _ => rfl⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x-ε < x+ε by linarith)
  exact ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩,fun ht => False.elim (h ht)⟩

theorem inputs_exist (lam σ : ℝ) (B : ℕ) :
    ∃ r : Inputs lam σ B, (RatVal lam → ∀ n, (r.l n:ℝ) = lam) ∧
      (RatVal σ → ∀ n, (r.s n:ℝ) = σ) := by
  choose l hl hl' using fun n => approximate lam _ (pow_pos (tau_pos B n) 32)
  choose s hs hs' using fun n => approximate σ _ (pow_pos (tau_pos B n) 32)
  choose c hc _ using fun n => approximate constant _ (rho_pos (width B n))
  exact ⟨⟨l,s,c,hl,hs,hc⟩,fun h n => hl' n h,fun h n => hs' n h⟩

variable (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B)

/-- Evaluate the formula on valid descriptions. Invalid identifiers
are never compared by the tree and have score zero. -/
def scores (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B) (n i : ℕ) : ℚ :=
  if hi : i ∈ d.ids n then
    (rational_score (show 0 < radius B n by linarith [(radius_large box (radius_bounds box n).1).1])
      ((d.exact_list n _).mpr ⟨i,hi,rfl⟩) (show RatVal (r.c n) from ⟨_,rfl⟩)
      (show RatVal (r.l n) from ⟨_,rfl⟩) (show RatVal (r.s n) from ⟨_,rfl⟩)).choose
  else 0

theorem rat_val_eq (x : ℝ) (h : RatVal x) : (h.choose:ℝ) = x := h.choose_spec.symm

theorem scores_eq {n i : ℕ} (hi : i ∈ d.ids n) :
    (scores box r d n i : ℝ) = score B n (r.l n) (r.s n) (r.c n) (d.decode n i) := by
  unfold scores
  rw [dite_eq_left hi]
  exact rat_val_eq _ _

theorem scores_accurate : ScoreBound lam σ d (scores box r d) := by
  intro n i hi
  rw [scores_eq box r d hi]
  exact score_error box ((d.exact_list n _).mpr ⟨i,hi,rfl⟩) (r.hc n) (r.hl n) (r.hs n)

end Witsenhausen.Score

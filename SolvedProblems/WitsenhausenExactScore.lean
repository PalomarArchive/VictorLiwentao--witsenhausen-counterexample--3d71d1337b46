module
public import SolvedProblems.WitsenhausenExactCells
public import SolvedProblems.WitsenhausenOutput

/-! Executable score on rational pieces. Its value is the same rational
number used for every valid identifier in the finite search. The
calculation accepts the rounded normalizing constant as input. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

open Grid
variable {B n : ℕ} {p : Pieces} {lam σ : ℝ}

theorem integralQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c : ℚ) :
    (integralQ B n c p:ℝ) = ∫ z, integrand B n c p.read z := by
  let Z := scoreRadius B n
  let T := Z + radius B n
  let Q := integrand B n c p.read
  let b (i : ℕ) := edge Z T i
  let f := cellQ B n (massQ B n c p) (firstQ B n c p)
  have hr : 0 < radius B n := by linarith [hp.lt]
  have hz : 0 < Z := by unfold Z scoreRadius; positivity
  have ht : 0 < T := by unfold T; positivity
  have h (i) (hi : i < cells Z T) : Gives Q (b i) (b (i+1)) (f i) := by
    have hi' : i < count B n := by rw [count_eq]; exact hi
    have h' := cellQ_eq hp c hi'
    rw [boundary_eq,boundary_eq] at h'
    exact h'
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := b) (n := cells Z T) (fun i hi => (h i hi).1)
  have h0 : b 0 = -Z := by simp [b,edge]
  have hlast : b (cells Z T) = Z := edge_last hz ht
  rw [h0,hlast,intervalIntegral.integral_of_le (by linarith),
    ←integral_Icc_eq_integral_Ioc] at hsum
  have hout : ∀ z ∉ Icc (-Z) Z, Q z = 0 :=
    fun z he => ite_eq_right (fun hh => he (abs_le.mp hh))
  change real (total f (count B n)) = ∫ z, Q z
  rw [val_total real,count_eq,←setIntegral_eq_integral_of_forall_compl_eq_zero hout,←hsum]
  exact Finset.sum_congr rfl fun i hi => (h i (Finset.mem_range.mp hi)).2

def scoreQ (B n : ℕ) (l s c : ℚ) (p : Pieces) : ℚ :=
  (1+l)*secondQ B n c p - 2*l*s*crossQ B n c p + l*s^2 - c*integralQ B n c p

theorem scoreQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (l s c : ℚ) :
    (scoreQ B n l s c p:ℝ) = score B n l s c p.read := by
  simp [scoreQ,secondQ_eq hp,crossQ_eq hp,integralQ_eq hp,score,combine]

theorem scoreQ_error (box : ParameterBox lam σ B) (r : Inputs lam σ B)
    (hp : p.Ordered (-radius B n) (radius B n)) (ha : Admissible B n p.read) :
    |(scoreQ B n (r.l n) (r.s n) (r.c n) p:ℝ) - risk lam σ B n p.read| ≤ tau B n^16 := by
  rw [scoreQ_eq hp]
  exact score_error box ha (r.hc n) (r.hl n) (r.hs n)

/-- Every listed word has a rational input representation. Every such
representation gives the specified score and the same finite decoder. -/
theorem listed (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {i : ℕ} (hi : i ∈ d.ids n) :
    (∃ u : Pieces, u.Ordered (-radius B n) (radius B n) ∧ u.read = d.decode n i) ∧
    ∀ u : Pieces, u.Ordered (-radius B n) (radius B n) → u.read = d.decode n i →
      scoreQ B n (r.l n) (r.s n) (r.c n) u = scores box r d n i ∧
      ∀ z : ℚ, (decoderQ B n (r.c n) u z:ℝ) = finiteDecoder B n (r.c n) (d.decode n i) z := by
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  refine ⟨Pieces.of_admissible hr ((d.exact_list n _).mpr ⟨i,hi,rfl⟩),fun u hu he => ⟨?_,?_⟩⟩
  · apply (Rat.cast_injective (α := ℝ))
    rw [scoreQ_eq hu,he,scores_eq box r d hi]
  intro z
  rw [decoderQ_eq hu,he]

end Witsenhausen.Score.Exact

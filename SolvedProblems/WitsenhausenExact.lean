module
public import SolvedProblems.WitsenhausenExactEncoder

/-! Certified rational controllers. Existence of a complete nonempty list
is proved by finiteness. Supplying the list to searchQ is the remaining
enumeration problem. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

open Grid
variable {B n : ℕ} {l s : ℚ}

theorem complete_exists (box : ParameterBox (l:ℝ) (s:ℝ) B) (n : ℕ) :
    ∃ a bs, Complete B n (a::bs) := by
  classical
  obtain ⟨d⟩ := catalogue_exists B
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  have h (i : ℕ) : ∃ u : Pieces, i ∈ d.ids n →
      u.Ordered (-radius B n) (radius B n) ∧ u.read = d.decode n i := by
    by_cases hi : i ∈ d.ids n
    · obtain ⟨u,hu⟩ := Pieces.of_admissible hr ((d.exact_list n _).mpr ⟨i,hi,rfl⟩)
      exact ⟨u,fun _ => hu⟩
    exact ⟨.leaf [],fun h => False.elim (hi h)⟩
  choose f hf using h
  let xs := (d.ids n).toList.map f
  have good : Complete B n xs := by
    constructor
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      have hi' := Finset.mem_toList.mp hi
      exact ⟨(hf i hi').1,(d.exact_list n _).mpr ⟨i,hi',(hf i hi').2.symm⟩⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := (d.exact_list n _).mp ha
    exact ⟨f i,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩,(hf i hi).2⟩
  obtain ⟨i,hi,_⟩ := d.cover box n
  have hm : f i ∈ xs := List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩
  cases hx : xs with
  | nil => simp [hx] at hm
  | cons a bs => exact ⟨a,bs,hx ▸ good⟩

/-- Existence of complete input and correctness for every such input.
The returned policies can be evaluated on rationals by bisection and
exact rational functions, respectively. -/
theorem rational_output (box : ParameterBox (l:ℝ) (s:ℝ) B) {p : ℕ} (hp : p ≤ (n+1)^2) :
    (∃ a bs, Complete B n (a::bs)) ∧
    ∀ a bs, Complete B n (a::bs) →
      let y := searchQ B n l s a bs
      let c := normalization B n
      Certified l s B n p y.2 c y.1.read ∧
      (∀ t : ℚ, ∀ k : ℕ, |(encoderQ B n y.1 t k:ℝ) - encode (radius B n) y.1.read t| ≤
        radius B n*(1/2:ℝ)^k) ∧
      (∀ z : ℚ, (decoderQ B n c y.1 z:ℝ) = finiteDecoder B n c y.1.read z) := by
  refine ⟨complete_exists box n,fun a bs hc => ?_⟩
  obtain ⟨hm,h⟩ := searchQ_correct box hc hp
  exact ⟨h,encoderQ_error h.valid,decoderQ_eq (hc.1 _ hm).1 _⟩

end Witsenhausen.Score.Exact

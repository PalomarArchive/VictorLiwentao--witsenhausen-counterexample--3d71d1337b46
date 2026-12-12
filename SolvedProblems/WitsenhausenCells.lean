module
public import SolvedProblems.WitsenhausenScoreScale

/-! The geometric integrand on the actual equal-width partition in §4. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid

def cells (Z T : ℝ) := ⌈20*Z*T⌉₊
def step (Z T : ℝ) := 2*Z/(cells Z T:ℝ)
def leftEnd (Z T z : ℝ) :=
  let d := step Z T
  min (-Z + d*⌊(z+Z)/d⌋) (Z-d)

theorem cell_step {Z T : ℝ} (hz : 0 < Z) (ht : 0 < T) :
    0 < step Z T ∧ step Z T ≤ 2*Z ∧ step Z T ≤ 1/(10*T) := by
  have hm : 20*Z*T ≤ (cells Z T:ℝ) := Nat.le_ceil _
  have hp : 0 < (cells Z T:ℝ) := lt_of_lt_of_le (by positivity) hm
  have hn : 0 < cells Z T := by exact_mod_cast hp
  have h₁ : (1:ℝ) ≤ cells Z T := by exact_mod_cast hn
  unfold step
  refine ⟨by positivity,div_le_self (by positivity) h₁,?_⟩
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith

theorem cell_location {Z T z : ℝ} (hz : 0 < Z) (ht : 0 < T) (hs : |z| ≤ Z) :
    |leftEnd Z T z| ≤ Z ∧ |z-leftEnd Z T z| ≤ 1/(10*T) := by
  obtain ⟨hd,hu,hb⟩ := cell_step hz ht
  have hcut := cut_bound hd (z+Z)
  have hn : 0 ≤ Grid.cut (step Z T) (z+Z) := by
    have e := cut_mono hd (show 0 ≤ z+Z by linarith [abs_le.mp hs])
    simpa [Grid.cut] using e
  have he : leftEnd Z T z = min (-Z + Grid.cut (step Z T) (z+Z)) (Z-step Z T) := rfl
  rw [he,abs_le,abs_le]
  rcases le_total (-Z + Grid.cut (step Z T) (z+Z)) (Z-step Z T) with h|h
  · rw [min_eq_left h]
    constructor <;> constructor <;> linarith [hcut.1,hcut.2,abs_le.mp hs]
  rw [min_eq_right h]
  constructor <;> constructor <;> linarith [hcut.1,hcut.2,abs_le.mp hs]

theorem measurable_word {P A : ℝ → ℝ} {δ η K x y : ℝ} {i k : ℕ}
    (hp : Measurable P) (w : Word P δ η K i k x y A) : Measurable A := by
  induction w with
  | @single x y Q i _ _ _ h =>
    have hq : Measurable Q := by
      rcases h with rfl|⟨_,_,_,rfl⟩
      · exact hp
      exact measurable_const
    unfold tilt
    fun_prop
  | join _ _ ih jh =>
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) ih jh

variable {B n : ℕ} {a : ℝ → ℝ} {c lam σ : ℝ}

theorem measurable_admissible (ha : Admissible B n a) : Measurable a := by
  obtain ⟨_,_,_,_,_,hw,rfl,_,_⟩ := ha
  exact (measurable_word (by unfold realPoly; fun_prop) hw).comp (by fun_prop : Measurable
    (fun t : ℝ => t/radius B n))

def integrand (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) :=
  let Z := scoreRadius B n
  let x := leftEnd Z (Z + radius B n) z
  if |z| ≤ Z then geometric (massPoly B n c a z) (firstPoly B n c a z)
    (massPoly B n c a x) (32*height B n^2) else 0

theorem measurable_series {W : ℕ} {R : ℝ} (ha : Measurable a) :
    Measurable (pZero W R c a) ∧ Measurable (pOne W R c a) := by
  have h₁ := (series_deriv_cont W).measurable
  have h₂ := (series_diff W).continuous.measurable
  have h₃ := (cont_Phi W c).measurable
  constructor
  · unfold pZero substitute
    refine Measurable.add (by fun_prop) (StronglyMeasurable.integral_prod_right
      (f := fun z t => -deriv (series W) (z-t)*(1-Phi W c (a t))) ?_).measurable
    unfold Function.uncurry
    fun_prop
  unfold pOne substitute
  refine Measurable.add (by fun_prop) (StronglyMeasurable.integral_prod_right
    (f := fun z t => (series W (z-t)-t*deriv (series W) (z-t))*(1-Phi W c (a t))) ?_).measurable
  unfold Function.uncurry
  fun_prop

theorem measurable_integrand (ha : Admissible B n a) : Measurable (integrand B n c a) := by
  have h₁ : Measurable (massPoly B n c a) := (measurable_series (measurable_admissible ha)).1
  have h₂ : Measurable (firstPoly B n c a) := (measurable_series (measurable_admissible ha)).2
  have h₃ (Z T : ℝ) : Measurable (leftEnd Z T) := by
    have hf : Measurable (fun x : ℝ => (⌊x⌋:ℝ)) :=
      Monotone.measurable (fun _ _ h => Int.cast_le.mpr (Int.floor_mono h))
    have hf' : Measurable (fun x : ℝ => (⌊(x+Z)/step Z T⌋:ℝ)) :=
      hf.comp (by fun_prop : Measurable (fun x => (x+Z)/step Z T))
    unfold leftEnd
    exact (measurable_const.add (measurable_const.mul hf')).min measurable_const
  unfold integrand geometric
  refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) ?_ measurable_const
  fun_prop

theorem quotient_estimate (h : ParameterBox lam σ B) (ha : Admissible B n a)
    (hc : |c-constant| ≤ rho (width B n)) :
    Integrable (integrand B n c a) ∧
    |constant * (∫ z, integrand B n c a z) -
      constant * (∫ z, posteriorTerm (encode (radius B n) a) z)| ≤ tau B n^55 := by
  apply computed_quotient h ha hc _ (measurable_integrand ha)
  · intro z hz
    exact ite_eq_right (not_le.mpr hz)
  intro z hz
  have hr := (radius_large h (radius_bounds h n).1).1
  have hp : 0 < scoreRadius B n := by
    unfold scoreRadius
    linarith [Nat.cast_nonneg (α := ℝ) (height B n)]
  obtain ⟨h₁,h₂⟩ := cell_location hp (show 0 < scoreRadius B n + radius B n by linarith) hz
  exact ⟨_,h₁,h₂,ite_eq_left hz⟩

end Witsenhausen.Score

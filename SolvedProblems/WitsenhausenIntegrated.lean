module
public import SolvedProblems.WitsenhausenObservation
public import SolvedProblems.WitsenhausenCostTransfer

/-! The integrated quotient estimate with the precise scoring window,
geometric degree and input tolerance of Lemma 4.1. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory

def posteriorTerm (f : ℝ → ℝ) (z : ℝ) := (first f z)^2 / mass f z

theorem measurable_posteriorTerm {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (posteriorTerm f) := by
  have hp : StronglyMeasurable (mass f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have hu : StronglyMeasurable (first f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => f s * kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  exact (hu.measurable.pow_const 2).div hp.measurable

theorem posteriorTerm_bound {R : ℝ} (hr : 0 ≤ R) (a : ℝ → ℝ) (z : ℝ) :
    |posteriorTerm (encode R a) z| ≤ R^2 * mass (encode R a) z := by
  have hp := mass_pos (encode_mono R a).measurable z
  rw [posteriorTerm,abs_of_nonneg (by positivity),div_le_iff₀ hp]
  have h := pow_le_pow_left₀ (abs_nonneg _) (first_bound hr a z) 2
  rw [sq_abs] at h
  linarith

def scoreRadius (B n : ℕ) := radius B n + 16*(height B n : ℝ)
def kernelRadius (B n : ℕ) := 2*(32*B^2*height B n) + 16*height B n

theorem kernelRadius_eq (B n : ℕ) :
    scoreRadius B n + radius B n = (kernelRadius B n : ℝ) := by
  unfold scoreRadius radius kernelRadius
  push_cast
  ring

theorem integrated_scale {lam σ : ℝ} {B : ℕ} (h : ParameterBox lam σ B) (n : ℕ) :
    9*(radius B n+1)^2*tau B n^60 + radius B n^2*(2*tau B n^124) ≤ tau B n^55 := by
  let R := radius B n
  let t := tau B n
  have hr : 64 ≤ R := (radius_large h (radius_bounds h n).1).1
  have hp : 0 < t := tau_pos _ _
  have hR : 0 < R := by linarith
  have hs : (R*t)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (show 0 ≤ R*t by positivity) (radius_scale B n) 2
  have ht : t^3 ≤ (1/4:ℝ)^3 := pow_le_pow_left₀ hp.le (tau_small _ _) 3
  have h1 : 38*(R*t)^2*t^3 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 3)]
  have h2 : 9*(R+1)^2 ≤ 36*R^2 := by nlinarith
  have h3 : t^124 ≤ t^60 := tau_pow _ _ (by decide)
  change 9*(R+1)^2*t^60 + R^2*(2*t^124) ≤ t^55
  linarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hp.le 55),
    mul_le_mul_of_nonneg_right h2 (pow_nonneg hp.le 60),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg R)]

/-- Q is the piecewise geometric integrand, extended by zero. At each
point the witness x is the cell's left endpoint and d its approximate
mass. No integrability hypothesis on Q is necessary. -/
theorem integrated_quotient {lam σ : ℝ} {B : ℕ} (h : ParameterBox lam σ B)
    (n : ℕ) (a Q : ℝ → ℝ) (hq : Measurable Q)
    (hout : ∀ z, scoreRadius B n < |z| → Q z = 0)
    (hc : ∀ z, |z| ≤ scoreRadius B n →
      let y := encode (radius B n) a
      let ε := (1/2:ℝ)^(kernelRadius B n^2) * tau B n^60
      ∃ x P M d : ℝ, |x| ≤ scoreRadius B n ∧ |z-x| ≤ 1/(10*(scoreRadius B n + radius B n)) ∧
        |P - mass y z| ≤ ε ∧ |M - first y z| ≤ ε ∧ |d - mass y x| ≤ ε ∧
        Q z = geometric P M d (32*height B n^2)) :
    Integrable Q ∧
    |constant * (∫ z, Q z) - constant * (∫ z, posteriorTerm (encode (radius B n) a) z)|
      ≤ tau B n^55 := by
  let R := radius B n
  let y := encode R a
  let K := 9*(R+1)^2*tau B n^60
  have hr : 64 ≤ R := (radius_large h (radius_bounds h n).1).1
  have hr' : 0 ≤ R := by linarith
  have hp := tau_pos B n
  have hy : Measurable y := (encode_mono R a).measurable
  have hY (s : ℝ) : |y s| ≤ R := abs_le.mpr (encode_mem hr' a s)
  have hb := posteriorTerm_bound hr' a
  have hm := measurable_posteriorTerm hy
  have hi : Integrable (posteriorTerm y) :=
    (integrate_mass_bound hy hY hm (sq_nonneg R) (sq_nonneg R) B n
      (fun z _ => hb z) (fun z _ => hb z)).1
  have hin (z : ℝ) (hz : |z| ≤ scoreRadius B n) :
      |Q z - posteriorTerm y z| ≤ K * mass y z := by
    obtain ⟨x,P,M,d,hx,hh,hP,hM,hd,he⟩ := hc z hz
    have ht : 0 < scoreRadius B n + R := by linarith [abs_nonneg z]
    have hbound := (scoring_cell_bound hr' ht a hz hx hh
      (kernelRadius_eq B n) B n hP hM hd).2.2.2
    rw [he]
    apply hbound.trans_eq
    unfold K y
    ring
  have ho (z : ℝ) (hz : scoreRadius B n < |z|) :
      |Q z - posteriorTerm y z| ≤ R^2 * mass y z := by
    rw [hout z hz,zero_sub,abs_neg]
    exact hb z
  obtain ⟨he,hb'⟩ := integrate_mass_bound hy hY (hq.sub hm)
    (show 0 ≤ K by unfold K; positivity) (sq_nonneg R) B n hin ho
  have hi' : Integrable Q := by
    simpa only [Pi.add_def,sub_add_cancel] using he.add hi
  refine ⟨hi',?_⟩
  rw [←mul_sub,←integral_sub hi' hi,abs_mul,abs_of_pos constant_pos]
  apply (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs constant_pos.le).trans
  exact hb'.trans (integrated_scale h n)

end Witsenhausen

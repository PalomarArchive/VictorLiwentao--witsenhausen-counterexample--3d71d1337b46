module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! The scalar Gaussian model and the posterior least-squares identity.
All Borel controls are allowed. Nonnegative extended integrals ensure that
a nonintegrable policy cannot receive zero cost by convention. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

abbrev normal := gaussianReal 0 1
abbrev Policy := {f : ℝ → ℝ // Measurable f}

def kernel (z y : ℝ) := Real.exp (-((z-y)^2 / 2))
def mass (f : ℝ → ℝ) (z : ℝ) := ∫ s, kernel z (f s) ∂normal
def first (f : ℝ → ℝ) (z : ℝ) := ∫ s, f s * kernel z (f s) ∂normal
def bayes (f : ℝ → ℝ) (z : ℝ) := first f z / mass f z
def loss (f : ℝ → ℝ) (z a : ℝ) := ∫ s, (f s - a)^2 * kernel z (f s) ∂normal

theorem kernel_pos (z y : ℝ) : 0 < kernel z y := Real.exp_pos _
theorem kernel_le (z y : ℝ) : kernel z y ≤ 1 :=
  Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))

theorem squared_bound (z a y : ℝ) : (y-a)^2 * kernel z y ≤ 4 + 2*(z-a)^2 := by
  have h : (z-y)^2 * kernel z y ≤ 2 := by
    unfold kernel
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((z-y)^2/2)]
  have hi : (y-a)^2 ≤ 2*(z-y)^2 + 2*(z-a)^2 := by nlinarith [sq_nonneg (2*z-y-a)]
  nlinarith [mul_le_mul_of_nonneg_right hi (kernel_pos z y).le,
    mul_le_mul_of_nonneg_left (kernel_le z y) (sq_nonneg (z-a))]

variable {f : ℝ → ℝ} (hf : Measurable f)
include hf

theorem int_kernel (z : ℝ) : Integrable (fun s => kernel z (f s)) normal := by
  apply Integrable.of_bound (by unfold kernel; fun_prop) 1
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,abs_of_pos (kernel_pos _ _)]
    exact kernel_le _ _

theorem int_loss (z a : ℝ) : Integrable (fun s => (f s - a)^2 * kernel z (f s)) normal := by
  apply Integrable.of_bound (by unfold kernel; fun_prop) (4 + 2*(z-a)^2)
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le)]
    exact squared_bound _ _ _

theorem int_first (z : ℝ) : Integrable (fun s => f s * kernel z (f s)) normal := by
  apply Integrable.of_bound (by unfold kernel; fun_prop) (5 + 2*z^2)
  refine Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos _ _)]
  have h := squared_bound z 0 (f s)
  simp only [sub_zero] at h
  have le : |f s| ≤ (f s)^2 + 1 := by nlinarith [sq_nonneg (|f s| - 1), sq_abs (f s)]
  nlinarith [mul_le_mul_of_nonneg_right le (kernel_pos z (f s)).le, kernel_le z (f s)]

theorem mass_pos (z : ℝ) : 0 < mass f z := by
  rw [mass, integral_pos_iff_support_of_nonneg (fun s => (kernel_pos _ _).le) (int_kernel hf z)]
  rw [show Function.support (fun s => kernel z (f s)) = Set.univ from
    Set.eq_univ_of_forall fun _ => (kernel_pos _ _).ne',measure_univ]
  exact zero_lt_one

theorem measurable_bayes : Measurable (bayes f) := by
  have hm : StronglyMeasurable (mass f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have hn : StronglyMeasurable (first f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => f s * kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  exact hn.measurable.div hm.measurable

theorem loss_decomposition (z a : ℝ) :
    loss f z a = loss f z (bayes f z) + (a - bayes f z)^2 * mass f z := by
  let b := bayes f z
  have e : first f z = b * mass f z := (div_mul_cancel₀ _ (mass_pos hf z).ne').symm
  have eq (s : ℝ) : (f s - a)^2 * kernel z (f s) =
      (f s - b)^2 * kernel z (f s) + ((2*(b-a)) * (f s * kernel z (f s)) +
        (a^2-b^2) * kernel z (f s)) := by ring
  unfold loss
  simp_rw [eq]
  have hi : Integrable (fun s => 2*(b-a) * (f s * kernel z (f s)) +
      (a^2-b^2) * kernel z (f s)) normal :=
    ((int_first hf z).const_mul (2*(b-a))).add ((int_kernel hf z).const_mul (a^2-b^2))
  rw [integral_add (int_loss hf z b) hi,
    integral_add ((int_first hf z).const_mul _) ((int_kernel hf z).const_mul _),
    integral_const_mul, integral_const_mul]
  change _ + (2*(b-a)*first f z + (a^2-b^2)*mass f z) = _ + (a-b)^2 * mass f z
  rw [e]
  congr 1
  ring

theorem loss_min (z a : ℝ) : loss f z (bayes f z) ≤ loss f z a := by
  rw [loss_decomposition hf z a]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (mass_pos hf z).le)

theorem loss_eq_iff (z a : ℝ) : loss f z a = loss f z (bayes f z) ↔ a = bayes f z := by
  rw [loss_decomposition hf z a,add_eq_left]
  simp [(mass_pos hf z).ne',sub_eq_zero]

end Witsenhausen

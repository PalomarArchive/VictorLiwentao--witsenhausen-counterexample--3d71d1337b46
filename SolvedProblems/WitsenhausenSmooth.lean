module
public import SolvedProblems.WitsenhausenRepresentation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Gaussian smoothing of the action loss. Two translated Gaussian
integrals dominate the derivative on each unit neighborhood. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set Filter Topology
open scoped ENNReal

def densityLoss (g : ℝ → ℝ) (t z : ℝ) := constant * ((t - g z)^2 * kernel z t)
def slopeLoss (g : ℝ → ℝ) (t z : ℝ) :=
  constant * ((2*(t-g z)+(t-g z)^2*(z-t))*kernel z t)

variable {g : ℝ → ℝ}

theorem int_densityLoss (hg : Measurable g) {t : ℝ} (ht : noiseLoss g t ≠ ⊤) :
    Integrable (densityLoss g t) := by
  refine ⟨by unfold densityLoss kernel; fun_prop,?_⟩
  have hn : 0 ≤ᵐ[volume] densityLoss g t := ae_of_all _ fun z =>
    mul_nonneg constant_pos.le (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le)
  rw [hasFiniteIntegral_iff_ofReal hn]
  unfold noiseLoss at ht
  rw [translated_loss hg] at ht
  exact lt_top_iff_ne_top.mpr ht

theorem int_density (t : ℝ) : Integrable (fun z => constant * kernel z t) := by
  have ht : noiseLoss (fun _ => t - 1) t ≠ ⊤ := by simp [noiseLoss]
  have hi := int_densityLoss measurable_const ht
  unfold densityLoss at hi
  simpa using hi

theorem densityLoss_deriv (g : ℝ → ℝ) (t z : ℝ) :
    HasDerivAt (fun y => densityLoss g y z) (slopeLoss g t z) t := by
  have h := ((((hasDerivAt_id' t).sub_const (g z)).pow 2).mul
    (((((hasDerivAt_id' t).const_sub z).pow 2).div_const 2).neg.exp)).const_mul constant
  convert h using 1
  · rfl
  · simp only [slopeLoss,kernel,Pi.pow_apply,Pi.neg_apply]
    ring

def majorant (g : ℝ → ℝ) (t z : ℝ) :=
  Real.exp 5 * (20*(constant*kernel z t) + 2*densityLoss g t z)

theorem majorant_nn (g : ℝ → ℝ) (t z : ℝ) : 0 ≤ majorant g t z := by
  have h := constant_pos
  have h' := kernel_pos z t
  unfold majorant densityLoss
  positivity

theorem slope_bound (g : ℝ → ℝ) (t y z : ℝ)
    (h₁ : |y-t| ≤ 3) (h₂ : |z-y| - (z-y)^2/2 ≤ 5 - (z-t)^2/2) :
    ‖slopeLoss g y z‖ ≤ majorant g t z := by
  have he : (|z-y|+1)*kernel z y ≤ Real.exp 5 * kernel z t := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (kernel_pos z y).le)
    unfold kernel
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith
  have hd : (y-g z)^2 + 1 ≤ 20 + 2*(t-g z)^2 := by
    nlinarith [sq_abs (y-t),sq_nonneg (y-t-(t-g z)),abs_nonneg (y-t)]
  have hp : |2*(y-g z)+(y-g z)^2*(z-y)| ≤ ((y-g z)^2+1) * (|z-y|+1) := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (y-g z))]
    nlinarith [sq_nonneg (|y-g z|-1),sq_abs (y-g z),abs_nonneg (z-y)]
  unfold slopeLoss majorant densityLoss
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos constant_pos,abs_mul,abs_of_pos (kernel_pos _ _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (kernel_pos z y).le) constant_pos.le)
  rw [mul_assoc ((y-g z)^2+1)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hd he
    (mul_nonneg (by positivity) (kernel_pos _ _).le) (by positivity)) constant_pos.le)
  exact le_of_eq (by ring)

theorem local_bound (g : ℝ → ℝ) (t y z : ℝ) (hy : y ∈ Icc (t-1) (t+1)) :
    ‖slopeLoss g y z‖ ≤ majorant g (t+2) z + majorant g (t-2) z := by
  obtain ⟨ha,hb⟩ := hy
  rcases le_total y z with h|h
  · apply le_add_of_le_of_nonneg _ (majorant_nn _ _ _)
    apply slope_bound
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · apply le_add_of_nonneg_of_le (majorant_nn _ _ _) _
    apply slope_bound
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h),
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem noise_deriv (hg : Measurable g) (hf : ∀ t, noiseLoss g t ≠ ⊤) (t : ℝ) :
    HasDerivAt (fun y => (noiseLoss g y).toReal) (∫ z, slopeLoss g t z) t := by
  have he : (fun y => (noiseLoss g y).toReal) = fun y => ∫ z, densityLoss g y z := by
    funext y
    rw [noiseLoss,translated_loss hg,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z => show 0 ≤ densityLoss g y z from
        mul_nonneg constant_pos.le (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le))
      (int_densityLoss hg (hf y)).aestronglyMeasurable]
    rfl
  have hi (x : ℝ) : Integrable (majorant g x) :=
    (((int_density x).const_mul 20).add ((int_densityLoss hg (hf x)).const_mul 2)).const_mul _
  rw [he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := densityLoss g) (F' := slopeLoss g)
    (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (.of_forall fun x => (int_densityLoss hg (hf x)).aestronglyMeasurable)
    (int_densityLoss hg (hf t)) (by unfold slopeLoss kernel; fun_prop)
    (ae_of_all _ fun z y hy => local_bound g t y z hy) ((hi _).add (hi _))
    (ae_of_all _ fun z y _ => densityLoss_deriv g y z)).2

end Witsenhausen

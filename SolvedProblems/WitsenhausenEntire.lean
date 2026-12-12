module
public import SolvedProblems.WitsenhausenStructure
public import Mathlib.Analysis.Complex.Liouville

/-! Entire continuation of the normalized loss in Lemma 2.2. The domination
argument requires only finite noise loss at all real translates. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

def complexDensity (g : ℝ → ℝ) (w : ℂ) (z : ℝ) :=
  (constant : ℂ) * ((w - g z)^2 * Complex.exp (-(((z:ℂ)-w)^2/2)))

def complexSlope (g : ℝ → ℝ) (w : ℂ) (z : ℝ) :=
  (constant : ℂ) * ((2*(w - g z)+(w - g z)^2*(z-w)) * Complex.exp (-(((z:ℂ)-w)^2/2)))

def entireLoss (lam σ : ℝ) (g : ℝ → ℝ) (w : ℂ) :=
  ((lam:ℂ)*w^2 + ∫ z, complexDensity g w z) / (2*lam*σ)

variable {g : ℝ → ℝ}

theorem entireLoss_real (lam σ : ℝ) (hg : Measurable g) (t : ℝ) :
    entireLoss lam σ g t = ↑(normalized lam σ g t) := by
  have h : complexDensity g t = fun z => (densityLoss g t z : ℂ) := by
    funext z
    simp [complexDensity,densityLoss,kernel]
  rw [entireLoss,h,integral_complex_ofReal,normalized_eq _ _ hg]
  push_cast
  rfl

theorem complexDensity_deriv (g : ℝ → ℝ) (w : ℂ) (z : ℝ) :
    HasDerivAt (fun u => complexDensity g u z) (complexSlope g w z) w := by
  have h := ((((hasDerivAt_id' w).sub_const (g z : ℂ)).pow 2).mul
    (((((hasDerivAt_id' w).const_sub (z : ℂ)).pow 2).div_const 2).neg.cexp)).const_mul (constant:ℂ)
  convert h using 1
  · rfl
  · simp only [complexSlope,Pi.pow_apply,Pi.neg_apply]
    ring

theorem norm_complexDensity (g : ℝ → ℝ) (w : ℂ) (z : ℝ) :
    ‖complexDensity g w z‖ =
      Real.exp (w.im^2/2) * (densityLoss g w.re z + w.im^2*(constant*kernel z w.re)) := by
  have he : (-(((z:ℂ)-w)^2/2)).re = w.im^2/2 + (-((z-w.re)^2/2)) := by
    rw [show (2 : ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.neg_re, Complex.div_ofReal_re]
    simp only [pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [complexDensity,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg constant_pos.le,
    Complex.norm_exp,he,Real.exp_add,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,densityLoss,kernel]
  ring

theorem complexDensity_int (hg : Measurable g) (hn : ∀ t, noiseLoss g t ≠ ⊤) (w : ℂ) :
    Integrable (complexDensity g w) := by
  refine Integrable.mono' (((int_densityLoss hg (hn w.re)).add
    ((int_density w.re).const_mul (w.im^2))).const_mul (Real.exp (w.im^2/2)))
    (by unfold complexDensity; fun_prop) (ae_of_all _ fun z => ?_)
  exact (norm_complexDensity g w z).le

def complexEnvelope (g : ℝ → ℝ) (K t z : ℝ) :=
  Real.exp (K^2/2+8) * ((32+K^2)*(constant*kernel z t) + 2*densityLoss g t z)

theorem complexEnvelope_nn (g : ℝ → ℝ) (K t z : ℝ) : 0 ≤ complexEnvelope g K t z := by
  have := constant_pos
  have := kernel_pos z t
  unfold complexEnvelope densityLoss
  positivity

theorem complexEnvelope_bound (g : ℝ → ℝ) (w : ℂ) (K t z : ℝ) (hi : |w.im| ≤ K)
    (hr : |w.re - t| ≤ 4) (hz : (z-t)^2 ≤ (z-w.re)^2 + 16) :
    ‖complexDensity g w z‖ ≤ complexEnvelope g K t z := by
  have hi' : w.im^2 ≤ K^2 := (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) hi 2)
  have hr' : (w.re-t)^2 ≤ 4^2 := (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) hr 2)
  have h₁ : (w.re-g z)^2 + w.im^2 ≤ 32+K^2 + 2*(t-g z)^2 := by
    nlinarith [sq_nonneg (w.re-t-(t-g z))]
  have h₂ : Real.exp (w.im^2/2)*kernel z w.re ≤ Real.exp (K^2/2+8)*kernel z t := by
    unfold kernel
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith
  rw [norm_complexDensity,complexEnvelope,densityLoss,densityLoss]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
    (mul_nonneg (Real.exp_pos _).le (kernel_pos _ _).le) (by positivity)) constant_pos.le
  linarith

theorem local_complex_bound (g : ℝ → ℝ) (w y : ℂ) (z : ℝ) (hy : dist y w ≤ 2) :
    ‖complexDensity g y z‖ ≤ complexEnvelope g (|w.im|+2) (w.re+2) z +
      complexEnvelope g (|w.im|+2) (w.re-2) z := by
  rw [dist_eq_norm] at hy
  have hi : |y.im| ≤ |w.im|+2 := by
    have h := (Complex.abs_im_le_norm (y-w)).trans hy
    rw [Complex.sub_im] at h
    linarith [abs_sub_abs_le_abs_sub y.im w.im]
  have hr := (Complex.abs_re_le_norm (y-w)).trans hy
  rw [Complex.sub_re, abs_le] at hr
  rcases le_total y.re z with h|h
  · apply le_add_of_le_of_nonneg _ (complexEnvelope_nn _ _ _ _)
    apply complexEnvelope_bound _ _ _ _ _ hi
    · rw [abs_le]; constructor <;> linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ w.re+2-y.re by linarith),
        mul_nonneg (show 0 ≤ w.re+2-y.re by linarith) (show 0 ≤ y.re-(w.re-2) by linarith)]
  · apply le_add_of_nonneg_of_le (complexEnvelope_nn _ _ _ _) _
    apply complexEnvelope_bound _ _ _ _ _ hi
    · rw [abs_le]; constructor <;> linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y.re-(w.re-2) by linarith),
        mul_nonneg (show 0 ≤ w.re+2-y.re by linarith) (show 0 ≤ y.re-(w.re-2) by linarith)]

theorem local_slope_bound (g : ℝ → ℝ) (w y : ℂ) (z : ℝ) (hy : y ∈ ball w 1) :
    ‖complexSlope g y z‖ ≤ complexEnvelope g (|w.im|+2) (w.re+2) z +
      complexEnvelope g (|w.im|+2) (w.re-2) z := by
  have hd : Differentiable ℂ (fun u => complexDensity g u z) :=
    fun u => (complexDensity_deriv g u z).differentiableAt
  rw [← (complexDensity_deriv g y z).deriv]
  apply le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1) hd.diffContOnCl (fun u hu =>
      local_complex_bound g w u z ((dist_triangle u y w).trans (by
        rw [mem_sphere.mp hu]; linarith [mem_ball.mp hy]))))
  rw [div_one]

theorem entireLoss_differentiable (lam σ : ℝ) (hg : Measurable g)
    (hn : ∀ t, noiseLoss g t ≠ ⊤) : Differentiable ℂ (entireLoss lam σ g) := by
  intro w
  have hi (K t : ℝ) : Integrable (complexEnvelope g K t) :=
    (((int_density t).const_mul (32+K^2)).add ((int_densityLoss hg (hn t)).const_mul 2)).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := complexDensity g) (F' := complexSlope g)
    (ball_mem_nhds w (by norm_num : (0:ℝ) < 1))
    (.of_forall fun y => (complexDensity_int hg hn y).aestronglyMeasurable)
    (complexDensity_int hg hn w) (by unfold complexSlope; fun_prop)
    (ae_of_all _ fun z y hy => local_slope_bound g w y z hy) ((hi _ _).add (hi _ _))
    (ae_of_all _ fun z y _ => complexDensity_deriv g y z)).2
  exact (DifferentiableAt.add (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => lam*u^2) w)
    h.differentiableAt).div_const _

end Witsenhausen

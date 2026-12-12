module
public import SolvedProblems.WitsenhausenApproximation

/-! Pointwise estimates for perturbing an optimal policy. On the central
Gaussian window we use Cauchy's estimate for the analytic action. Outside
it we bound the entire cost of the bounded competitor. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set Metric
open scoped ENNReal
variable {lam σ B R : ℝ} {f g : ℝ → ℝ}

theorem normalized_slope_bound (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (t : ℝ) :
    ‖deriv (normalized lam σ (bayes f)) t‖ ≤ 2*(32*B^4)*(2+|t|)^2 := by
  let F := entireLoss lam σ (bayes f)
  have hd : Differentiable ℂ F :=
    entireLoss_differentiable _ _ (measurable_bayes hf) (noise_finite h.lam_pos h.sigma hf opt)
  have he := (real_derivative hd (entireLoss_real _ _ (measurable_bayes hf))).2 t
  rw [←Complex.norm_real,←he]
  apply le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1) hd.diffContOnCl (C := 2*(32*B^4)*(2+|t|)^2) ?_) (by rw [div_one])
  intro z hz
  apply (entireLoss_growth h hf opt z).trans
  have ht := dist_triangle z (t:ℂ) 0
  rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,mem_sphere.mp hz] at ht
  have hi := Complex.abs_im_le_norm (z-(t:ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,←dist_eq_norm,mem_sphere.mp hz] at hi
  have he' : Real.exp (z.im^2/2) ≤ 2 := by
    apply le_trans (b := Real.exp (1/2))
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_abs z.im,abs_nonneg z.im]
    · apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      norm_num
  rw [show 2*(32*B^4)*(2+|t|)^2 = 32*B^4*(2+|t|)^2*2 by ring]
  apply mul_le_mul _ he' (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem window_slope (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) {x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |normalized lam σ (bayes f) y - normalized lam σ (bayes f) x| ≤ R^8 * |y-x| := by
  obtain ⟨h64,hb⟩ := radius_large h hR
  have hp : 0 < R := by linarith
  have hB := h.pos
  have hd := (normalized_smooth h.lam_pos h.sigma hf opt).1
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  apply (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (fun t _ => hd t)
    _ (abs_le.mp hx) (abs_le.mp hy)
  intro t ht
  have ht' : |t| ≤ R := abs_le.mpr ht
  apply (normalized_slope_bound h hf opt t).trans
  calc
    _ ≤ 2*(32*R^4)*(2*R)^2 := by gcongr; linarith
    _ = 256*R^6 := by ring
    _ ≤ R^2*R^6 := by gcongr; nlinarith
    _ = R^8 := by ring

theorem action_real (hl : 0 < lam) (g : ℝ → ℝ) (hn : ∀ t, noiseLoss g t ≠ ⊤)
    (s y : ℝ) : (action lam σ g s y).toReal = lam*(y-σ*s)^2 + (noiseLoss g y).toReal := by
  rw [action,ENNReal.toReal_add ENNReal.ofReal_ne_top (hn _),ENNReal.toReal_ofReal (by positivity)]

theorem action_window (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) {s x y : ℝ}
    (hs : |s| ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    (action lam σ (bayes f) s y).toReal ≤
      (action lam σ (bayes f) s x).toReal + R^12*|y-x| := by
  obtain ⟨h64,hb⟩ := radius_large h hR
  have hp : 0 < R := by linarith
  have hl := h.lam_pos
  have hσ := h.sigma
  have h₁ := (le_abs_self _).trans (window_slope h hf opt hR hx hy)
  have h₂ : -(s*(y-x)) ≤ R*|y-x| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    gcongr
  have h₃ : 2*lam*σ*(R^8+R) ≤ R^12 := by
    have h8 : R ≤ R^8 := le_self_pow₀ (by linarith) (by decide)
    calc
      _ ≤ 2*R*R*(R^8+R^8) := by gcongr <;> linarith [h.lam_hi,h.sigma_hi]
      _ = 4*R^10 := by ring
      _ ≤ R^2*R^10 := by gcongr; nlinarith
      _ = _ := by ring
  unfold normalized at h₁
  rw [←sub_div,div_le_iff₀ (by positivity)] at h₁
  rw [action_real hl _ (noise_finite hl hσ hf opt),action_real hl _ (noise_finite hl hσ hf opt)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*lam*σ by positivity),
    mul_le_mul_of_nonneg_right h₃ (abs_nonneg (y-x))]

theorem action_bounded (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) (s : ℝ) {y : ℝ}
    (hy : |y| ≤ R) :
    (action lam σ (bayes f) s y).toReal ≤ R^12*(1+|s|)^2 := by
  obtain ⟨h64,hb⟩ := radius_large h hR
  have hp : 0 < R := by linarith
  have hl := h.lam_pos
  have hs := h.sigma
  have hy' : |y-σ*s| ≤ R*(1+|s|) := by
    have he := abs_sub y (σ*s)
    rw [abs_mul,abs_of_pos hs] at he
    linarith [mul_le_mul_of_nonneg_right (h.sigma_hi.trans hb) (abs_nonneg s)]
  have hu := (noise_upper hl hs hf opt y).trans (pow_le_pow_left₀ (by positivity)
    (show 3*|y|+2*σ+2 ≤ 6*R by linarith [h.sigma_hi]) 2)
  have hv : 36*R^2 ≤ R^3 := by
    rw [pow_succ R 2,mul_comm (R^2)]
    gcongr; linarith
  have hw : 2*R^3 ≤ R^12 := by
    apply le_trans (b := R^4)
    · rw [pow_succ R 3,mul_comm (R^3)]
      gcongr; linarith
    exact pow_le_pow_right₀ (by linarith) (by decide)
  rw [action_real hl _ (noise_finite hl hs hf opt),←sq_abs (y-σ*s)]
  have ha := mul_le_mul (h.lam_hi.trans hb) (pow_le_pow_left₀ (abs_nonneg _) hy' 2)
    (sq_nonneg _) hp.le
  have ht : 1 ≤ (1+|s|)^2 := by nlinarith [abs_nonneg s]
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (1+|s|)),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ R^3 by positivity)]

end Witsenhausen

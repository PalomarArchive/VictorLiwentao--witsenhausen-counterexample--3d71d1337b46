module
public import SolvedProblems.WitsenhausenEntire

/-! Global bounds for the complex extension with the constants of Section 2. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory
open scoped ENNReal

structure ParameterBox (lam σ B : ℝ) : Prop where
  size : 2 ≤ B
  lam_lo : B⁻¹ ≤ lam
  lam_hi : lam ≤ B
  sigma_lo : B⁻¹ ≤ σ
  sigma_hi : σ ≤ B

variable {lam σ B : ℝ} {f g : ℝ → ℝ}

theorem ParameterBox.pos (h : ParameterBox lam σ B) : 0 < B := by linarith [h.size]
theorem ParameterBox.lam_pos (h : ParameterBox lam σ B) : 0 < lam :=
  (inv_pos.mpr h.pos).trans_le h.lam_lo
theorem ParameterBox.sigma (h : ParameterBox lam σ B) : 0 < σ :=
  (inv_pos.mpr h.pos).trans_le h.sigma_lo

theorem integral_density (t : ℝ) : (∫ z, constant * kernel z t) = 1 := by
  have h := normalized_eq 1 1 (measurable_const (a := t-1)) t
  simp [normalized,noiseLoss,densityLoss] at h
  linarith

theorem integral_densityLoss (hg : Measurable g) (t : ℝ) :
    (∫ z, densityLoss g t z) = (noiseLoss g t).toReal := by
  have h := normalized_eq 1 1 hg t
  unfold normalized at h
  linarith

theorem integral_complex_norm (hg : Measurable g) (hn : ∀ t, noiseLoss g t ≠ ⊤) (w : ℂ) :
    (∫ z, ‖complexDensity g w z‖) =
      Real.exp (w.im^2/2) * ((noiseLoss g w.re).toReal + w.im^2) := by
  simp_rw [norm_complexDensity]
  rw [integral_const_mul, integral_add (int_densityLoss hg (hn w.re))
    ((int_density w.re).const_mul _),integral_const_mul, integral_densityLoss hg,
    integral_density,mul_one]

/-- The absolute first moment of a standard Gaussian is bounded using
2|n| ≤ 1+n². This gives the same square as the L² triangle inequality. -/
theorem noise_upper (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (t : ℝ) :
    (noiseLoss (bayes f) t).toReal ≤ (3*|t|+2*σ+2)^2 := by
  let A := 3*|t|+2*σ
  have hA : 0 ≤ A := by unfold A; positivity
  have upper (n : ℝ) : (t-bayes f (t+n))^2 ≤ (A^2+2*A) + (4+2*A)*n^2 := by
    have h : |t-bayes f (t+n)| ≤ A + 2*|n| := by
      unfold A
      linarith [abs_sub t (bayes f (t+n)),decoder_growth hl hs hf opt (t+n),abs_add_le t n]
    rw [←sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
    nlinarith [mul_nonneg hA (sq_nonneg (|n|-1)),
      congrArg (fun x => A*x) (sq_abs n),sq_abs n]
  have hn : Integrable (fun n : ℝ => (4+2*A)*n^2) normal :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.const_mul _
  have hi : Integrable (fun n : ℝ => (A^2+2*A) + (4+2*A)*n^2) normal :=
    (integrable_const _).add hn
  have hnn := ae_of_all normal fun n => (sq_nonneg _).trans (upper n)
  have hu := lintegral_mono (μ := normal) (fun n => ENNReal.ofReal_le_ofReal (upper n))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hu
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    integral_add (integrable_const _) hn,integral_const,probReal_univ,one_smul,
    integral_const_mul,gaussian_second]
  change _ ≤ (A+2)^2
  exact le_of_eq (by ring)

theorem normalized_lower (hl : 0 < lam) (hs : 0 < σ) (g : ℝ → ℝ) (t : ℝ) :
    t^2/(2*σ) ≤ normalized lam σ g t := by
  unfold normalized
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg hs.le (ENNReal.toReal_nonneg (a := noiseLoss g t))]

theorem normalized_zero (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) : normalized lam σ (bayes f) 0 ≤ 8*B^2 := by
  have hl := h.lam_pos
  have hs := h.sigma
  have hb := h.pos
  have hσ : 1 ≤ σ*B := (inv_le_iff_one_le_mul₀ hb).mp h.sigma_lo
  have hlb : 1 ≤ lam*B := (inv_le_iff_one_le_mul₀ hb).mp h.lam_lo
  have hsq : (2*σ+2)^2 ≤ 16*B*σ := by
    nlinarith [mul_le_mul_of_nonneg_right h.sigma_hi hs.le, h.size,
      mul_le_mul_of_nonneg_right h.size hs.le]
  have h0 := noise_upper hl hs hf opt 0
  simp only [abs_zero,mul_zero,zero_add] at h0
  rw [normalized,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hlb (show 0 ≤ B*σ by positivity)]

theorem entireLoss_growth (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (w : ℂ) :
    ‖entireLoss lam σ (bayes f) w‖ ≤ 32*B^4*(1+‖w‖)^2*Real.exp (w.im^2/2) := by
  have hl := h.lam_pos
  have hs := h.sigma
  have hb := h.pos
  have hσ : 1 ≤ σ*B := (inv_le_iff_one_le_mul₀ hb).mp h.sigma_lo
  have hlb : 1 ≤ lam*B := (inv_le_iff_one_le_mul₀ hb).mp h.lam_lo
  have hbw := mul_le_mul_of_nonneg_right h.size (norm_nonneg w)
  have hr : 3*|w.re|+2*σ+2 ≤ 3*B*(1+‖w‖) := by
    nlinarith [h.size,h.sigma_hi,Complex.abs_re_le_norm w,norm_nonneg w]
  have hi : w.im^2 ≤ ‖w‖^2 := (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm w) 2)
  have hsq := (noise_upper hl hs hf opt w.re).trans (pow_le_pow_left₀ (by positivity) hr 2)
  have hcoef : lam + 1 ≤ 55*B^2 := by nlinarith [h.size,h.lam_hi]
  have hc : lam*‖w‖^2 + ((noiseLoss (bayes f) w.re).toReal + w.im^2) ≤
      64*B^2*(1+‖w‖)^2 := by
    linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (1+‖w‖)),
      mul_nonneg (show 0 ≤ lam+1 by positivity) (show 0 ≤ 1+2*‖w‖ by positivity)]
  have h1 : 1 ≤ Real.exp (w.im^2/2) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ B^2 * lam * σ := by
    linarith [one_le_mul_of_one_le_of_one_le hlb hσ]
  rw [entireLoss,norm_div,norm_mul,norm_mul,Complex.norm_of_nonneg hl.le,
    Complex.norm_of_nonneg hs.le,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,Complex.norm_of_nonneg hl.le,norm_pow]
  apply le_trans (add_le_add
    (le_mul_of_one_le_right (by positivity : 0 ≤ lam*‖w‖^2) h1)
    (norm_integral_le_integral_norm _))
  rw [integral_complex_norm (measurable_bayes hf) (noise_finite hl hs hf opt)]
  linarith [mul_le_mul_of_nonneg_right hc (Real.exp_pos (w.im^2/2)).le,
    mul_le_mul_of_nonneg_left h2
      (show 0 ≤ B^2*(1+‖w‖)^2*Real.exp (w.im^2/2) by positivity)]

theorem normalized_upper (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (t : ℝ) :
    normalized lam σ (bayes f) t ≤ 32*B^4*(1+|t|)^2 := by
  have hu := entireLoss_growth h hf opt t
  rw [entireLoss_real _ _ (measurable_bayes hf)] at hu
  apply (le_abs_self _).trans
  simpa [Complex.norm_real,Real.norm_eq_abs] using hu

end Witsenhausen

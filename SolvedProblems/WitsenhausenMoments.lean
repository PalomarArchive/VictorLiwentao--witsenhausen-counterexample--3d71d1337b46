module
public import SolvedProblems.WitsenhausenExistence

/-! Comparison with the zero policy and the posterior second moment
inequality. The latter uses negative correlation with a decreasing weight. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem gaussian_second : (∫ x, x^2 ∂normal) = 1 := by
  have h : Var[id; normal] = 1 := variance_id_gaussianReal
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa only [id_eq,normal,integral_id_gaussianReal,sub_zero] using h

theorem value_upper (lam σ : ℝ) :
    value lam σ ≤ ENNReal.ofReal lam * ENNReal.ofReal (σ^2) := by
  let z : Policy := ⟨fun _ => 0,measurable_const⟩
  apply le_trans (iInf_le_of_le z (iInf_le _ z) : value lam σ ≤ cost lam σ z.val z.val)
  have hi : Integrable (fun x : ℝ => σ^2*x^2) normal :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq.const_mul _
  simp only [z,cost,estimation,zero_sub,neg_sq,mul_pow,sub_zero,zero_pow (by decide : 2 ≠ 0),
    ENNReal.ofReal_zero,lintegral_zero,add_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by
    change 0 ≤ σ^2*x^2; positivity), integral_const_mul,gaussian_second,mul_one]

variable {f g : ℝ → ℝ} {lam σ : ℝ}

theorem optimal_moment (hl : 0 < lam) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) :
    MemLp f 2 normal ∧ (∫ s, (f s)^2 ∂normal) ≤ 4*σ^2 := by
  have ht := le_trans (le_self_add : ENNReal.ofReal lam *
    (∫⁻ s, ENNReal.ofReal ((f s - σ*s)^2) ∂normal) ≤ cost lam σ f g)
    (opt.le.trans (value_upper lam σ))
  have hd := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hl).ne'
    ENNReal.ofReal_ne_top).mp ht
  have hnn : 0 ≤ᵐ[normal] (fun s => (f s - σ*s)^2) := ae_of_all _ fun _ => sq_nonneg _
  have hi : Integrable (fun s => (f s - σ*s)^2) normal :=
    ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal hnn).mpr (hd.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hd
  have hm := (memLp_two_iff_integrable_sq
    (show AEStronglyMeasurable (fun s => f s - σ*s) normal by fun_prop)).mpr hi
  have hg : MemLp id 2 normal := memLp_id_gaussianReal' 2 (by norm_num)
  have hF : MemLp f 2 normal := by
    simpa [Pi.add_def] using hm.add (hg.const_mul σ)
  refine ⟨hF,?_⟩
  have hu : Integrable (fun s => 2*(f s-σ*s)^2) normal := hi.const_mul 2
  have hv : Integrable (fun s => 2*σ^2*s^2) normal := hg.integrable_sq.const_mul _
  apply le_trans (integral_mono hF.integrable_sq (hu.add hv) (fun s => by
    simp only [Pi.add_apply]; nlinarith [sq_nonneg (f s - 2*σ*s)]))
  simp only [Pi.add_apply]
  rw [integral_add hu hv, integral_const_mul, integral_const_mul, gaussian_second]
  linarith

theorem posterior_moment (hf : Measurable f) (h : MemLp f 2 normal) (z : ℝ) :
    (z-bayes f z)^2 ≤ ∫ s, (f s-z)^2 ∂normal := by
  let U := ∫ s, (f s-z)^2 ∂normal
  let w := Real.exp (-(U/2))
  have hi : Integrable (fun s => (f s-z)^2) normal := (h.sub (memLp_const z)).integrable_sq
  have hL : Integrable (fun s => (f s-z)^2*kernel z (f s) - U*kernel z (f s)) normal :=
    (int_loss hf z z).sub ((int_kernel hf z).const_mul U)
  have hR : Integrable (fun s => ((f s-z)^2-U)*w) normal :=
    (hi.sub (integrable_const U)).mul_const w
  have hu := integral_mono hL hR (fun s => by
    have hk : kernel z (f s) = Real.exp (-((f s-z)^2/2)) := by
      unfold kernel; rw [sub_sq_comm]
    rw [← sub_mul,hk]
    rcases le_total ((f s-z)^2) U with hle|hle
    · exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (by linarith)) (sub_nonpos.mpr hle)
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sub_nonneg.mpr hle))
  rw [integral_sub (int_loss hf z z) ((int_kernel hf z).const_mul _), integral_const_mul,
    integral_mul_const,integral_sub hi (integrable_const U), integral_const,
    probReal_univ,one_smul] at hu
  change loss f z z - U * mass f z ≤ (U-U)*w at hu
  have hn : 0 ≤ loss f z (bayes f z) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (kernel_pos _ _).le
  rw [loss_decomposition hf z z] at hu
  exact le_of_mul_le_mul_right (by change _ ≤ U*mass f z; linarith) (mass_pos hf z)

end Witsenhausen

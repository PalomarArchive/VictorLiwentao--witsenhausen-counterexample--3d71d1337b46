module
public import SolvedProblems.WitsenhausenMoments

/-! Every optimal pair admits a representative that responds optimally
at every state. The posterior has the linear growth bound of Section 2. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {f g : ℝ → ℝ} {lam σ : ℝ}
    (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ)
include hl hs hf opt

theorem decoder_growth (z : ℝ) : |bayes f z| ≤ 2*|z| + 2*σ := by
  obtain ⟨hm,hb⟩ := optimal_moment hl hf opt
  have hv := variance_nonneg f normal
  rw [variance_eq_sub hm] at hv
  simp only [Pi.pow_apply] at hv
  have hμ : |∫ s, f s ∂normal| ≤ 2*σ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith
  have hi : Integrable (fun s => 2*z*f s) normal :=
    (hm.integrable (by norm_num)).const_mul _
  have hu := posterior_moment hf hm z
  simp_rw [show ∀ s, (f s - z)^2 = (f s)^2 - 2*z*f s + z^2 from fun s => by ring] at hu
  rw [integral_add (show Integrable (fun s => (f s)^2 - 2*z*f s) normal from hm.integrable_sq.sub hi) (integrable_const _),
    integral_sub hm.integrable_sq hi, integral_const_mul, integral_const,
    probReal_univ,one_smul] at hu
  have hp : -(z * ∫ s, f s ∂normal) ≤ |z| * (2*σ) :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hμ (abs_nonneg _))
  have hz : |z - bayes f z| ≤ |z| + 2*σ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    nlinarith [sq_abs z]
  linarith [abs_sub_abs_le_abs_sub (bayes f z) z,abs_sub_comm z (bayes f z)]

theorem noise_finite (y : ℝ) : noiseLoss (bayes f) y ≠ ⊤ := by
  have hn : MemLp id 2 normal := memLp_id_gaussianReal' 2 (by norm_num)
  have hb : MemLp (fun n => bayes f (y+n)) 2 normal := by
    have := continuous_bayes hf
    apply ((((memLp_const y).add hn).norm.const_mul 2).add (memLp_const (2*σ))).mono (by fun_prop)
    refine ae_of_all _ fun n => ?_
    simp only [Real.norm_eq_abs,Pi.add_apply,id_eq]
    exact (decoder_growth hl hs hf opt _).trans (le_abs_self _)
  exact ((memLp_const y).sub hb).integrable_sq.lintegral_lt_top.ne

theorem optimal_response (hg : Measurable g) :
    ∃ F, f =ᵐ[normal] F ∧ Response lam σ (bayes f) F := by
  have hb := measurable_bayes hf
  have he : cost lam σ f (bayes f) = value lam σ :=
    le_antisymm ((best_decoder lam σ hf hg).trans_eq opt) (value_le _ _ hf)
  obtain ⟨r,hr⟩ := response_exists hl hb (he.trans_ne (value_finite _ _))
  have hm := (hr.mono hl hs).measurable
  have hu : cost lam σ r (bayes f) = value lam σ :=
    le_antisymm ((hr.improves hl hs hf).trans_eq he)
      ((value_le _ _ hm).trans (best_decoder _ _ hm hb))
  rw [action_cost hl _ hf] at he
  rw [action_cost hl _ hm] at hu
  have ha : (fun s => action lam σ (bayes f) s (r s)) =ᵐ[normal]
      (fun s => action lam σ (bayes f) s (f s)) := by
    apply ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun s => (hr s).2 (f s))
      (hu.trans_ne (value_finite _ _)) _ (he.trans hu.symm).le
    have hn := (noise_lsc hb).measurable
    unfold action
    fun_prop
  classical
  let F (s : ℝ) := if action lam σ (bayes f) s (r s) = action lam σ (bayes f) s (f s)
    then f s else r s
  refine ⟨F,?_,?_⟩
  · filter_upwards [ha] with s h
    exact (ite_eq_left h).symm
  · intro s
    have h : action lam σ (bayes f) s (F s) = action lam σ (bayes f) s (r s) := by
      unfold F
      split
      · exact Eq.symm (by assumption)
      · rfl
    rw [h]
    exact hr s

end Witsenhausen

module
public import SolvedProblems.WitsenhausenLayer

/-! The Gaussian mixed moment and the encoder second moment in Lemma 4.1. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set MeasureTheory ProbabilityTheory Filter Topology
variable {R : ℝ} {a : ℝ → ℝ}

def density (x : ℝ) := constant * Real.exp (-(1/2)*x^2)

theorem density_eq (x : ℝ) : density x = gaussianPDFReal 0 1 x := by
  simp only [density,constant,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  congr 2
  ring

theorem integral_tail_first (x : ℝ) :
    (∫ s in Ioi x, s * Real.exp (-(1/2)*s^2)) = Real.exp (-(1/2)*x^2) := by
  let F : ℝ → ℝ := fun s => -Real.exp (-(1/2)*s^2)
  have hd (s : ℝ) : HasDerivAt F (s * Real.exp (-(1/2)*s^2)) s := by
    convert (((((hasDerivAt_id' s).pow 2).const_mul (-(1/2):ℝ))).exp).neg using 1
    simp only [Pi.pow_apply]
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ (0:ℕ))).const_mul_atTop
        (show 0 < (1/2:ℝ) by norm_num))
    simpa only [F,Function.comp_def,neg_mul,neg_zero] using h.neg
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).integrableOn
    (s := Ioi x)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hi ht]
  simp [F]

theorem bit_cross (x : ℝ) : (∫ s, s * bit x s ∂normal) = density x := by
  rw [normal,integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he : (fun s : ℝ => gaussianPDFReal 0 1 s • (s*bit x s)) =
      (Ioi x).indicator (fun s => constant * (s*Real.exp (-(1/2)*s^2))) := by
    funext s
    rw [←density_eq,density,smul_eq_mul]
    by_cases h : x < s
    · rw [indicator_of_mem (show s ∈ Ioi x from h)]
      simp only [bit,ite_eq_left h]
      ring
    simp [indicator,bit,h]
  rw [he,integral_indicator measurableSet_Ioi,integral_const_mul,integral_tail_first,density]

theorem layer_cross (hr : 0 ≤ R) (hm : MonotoneOn a (Icc (-R) R)) :
    (∫ s, s * encode R a s ∂normal) = ∫ t in Icc (-R) R, density (a t) := by
  obtain ⟨c,hc,he,henc⟩ := window_extension hr hm
  have hi : Integrable (fun s => s) normal :=
    (show MemLp id 2 normal from memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num)
  have hprod : Integrable (Function.uncurry (fun s t => s * bit (c t) s))
      (normal.prod (volume.restrict (Icc (-R) R))) := by
    have hh := hi.comp_fst (volume.restrict (Icc (-R) R))
    apply hh.norm.mono' (hh.aestronglyMeasurable.mul
      (bit_meas (hc.measurable.comp measurable_snd) measurable_fst).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      simp only [Pi.mul_apply,Function.comp_apply,bit]; split <;> simp
  have hj : Integrable (fun s => ∫ t in Icc (-R) R, s * bit (c t) s) normal := hprod.integral_prod_left
  have ee (s : ℝ) : s * encode R c s =
      s * (-R) + ∫ t in Icc (-R) R, s * bit (c t) s := by
    rw [encode_eq _ _ hc.measurable,mul_add,integral_const_mul]
    simp [indicator,bit]
  rw [←henc]
  simp_rw [ee]
  rw [integral_add (hi.mul_const _) hj,integral_mul_const,
    show (∫ s, s ∂normal) = 0 from integral_id_gaussianReal,zero_mul,zero_add,integral_integral_swap hprod]
  simp_rw [bit_cross]
  exact setIntegral_congr_fun measurableSet_Icc (fun t ht => congrArg density (he ht))

theorem layer_second (hr : 0 ≤ R) (hm : MonotoneOn a (Icc (-R) R)) :
    (∫ s, (encode R a s)^2 ∂normal) = R^2 + ∫ t in Icc (-R) R, 2*t*(1-cdf (a t)) := by
  have hd (t : ℝ) : HasDerivAt (fun x => x^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  simpa only [neg_sq] using layer_moment hr hm hd (by fun_prop)

end Witsenhausen

module
public import SolvedProblems.WitsenhausenMoments
public import SolvedProblems.WitsenhausenArea

/-! Exact cost formula underlying the rational scoring calculation. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {f : ℝ → ℝ}

theorem estimation_formula (hf : Measurable f) (hm : MemLp f 2 normal) :
    (estimation f (bayes f)).toReal = (∫ s, (f s)^2 ∂normal) -
      constant * ∫ z, (first f z)^2 / mass f z := by
  have he := estimation_split hf (measurable_const (a := (0:ℝ)))
  have hz : estimation f (fun _ => 0) = ∫⁻ s, ENNReal.ofReal ((f s)^2) ∂normal := by
    simp [estimation]
  have hb : ∀ z, (0 - bayes f z)^2 * mass f z = (first f z)^2 / mass f z := by
    intro z
    have h := (mass_pos hf z).ne'
    rw [zero_sub,neg_sq,bayes]
    field_simp
  rw [hz] at he
  simp_rw [hb] at he
  have hn := hm.integrable_sq.lintegral_lt_top.ne
  have hfin := ENNReal.add_ne_top.mp (he ▸ hn :
    estimation f (bayes f) +
      (∫⁻ z, ENNReal.ofReal (constant * (first f z ^ 2 / mass f z))) ≠ ⊤)
  have hi := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hfin.1 hfin.2,← ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofReal
    (integral_nonneg fun _ => sq_nonneg _)] at hi
  have hp : StronglyMeasurable (mass f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have hu : StronglyMeasurable (first f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => f s * kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have hq := integral_eq_lintegral_of_nonneg_ae
    (f := fun z => constant * (first f z ^ 2 / mass f z)) (μ := volume)
    (ae_of_all _ fun z => mul_nonneg constant_pos.le
      (div_nonneg (sq_nonneg _) (mass_pos hf z).le))
    (measurable_const.mul ((hu.measurable.pow_const 2).div hp.measurable)).aestronglyMeasurable
  rw [integral_const_mul] at hq
  rw [←hq] at hi
  linarith

theorem cost_formula {lam : ℝ} (hl : 0 ≤ lam) (σ : ℝ) (hf : Measurable f)
    (hm : MemLp f 2 normal) :
    (reduced lam σ f).toReal =
      (1+lam)*(∫ s, (f s)^2 ∂normal) - 2*lam*σ*(∫ s, s*f s ∂normal) + lam*σ^2 -
        constant * ∫ z, (first f z)^2 / mass f z := by
  have hx : MemLp id 2 normal := memLp_id_gaussianReal' 2 (by norm_num)
  have hi : Integrable (fun s => (f s - σ*s)^2) normal :=
    (hm.sub (hx.const_mul σ)).integrable_sq
  have hu : Integrable (fun s => 2*σ*(s*f s)) normal :=
    (hx.integrable_mul hm).const_mul _
  have hv : Integrable (fun s => σ^2*s^2) normal := hx.integrable_sq.const_mul _
  have hw : Integrable (fun s => (f s)^2 - 2*σ*(s*f s)) normal := hm.integrable_sq.sub hu
  have hn := ENNReal.add_ne_top.mp (reduced_finite lam σ hf hm)
  rw [reduced,cost,ENNReal.toReal_add hn.1 hn.2,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hl,←ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofReal
    (integral_nonneg fun _ => sq_nonneg _),estimation_formula hf hm]
  simp_rw [show ∀ s, (f s-σ*s)^2 = (f s)^2 - 2*σ*(s*f s) + σ^2*s^2 from fun _ => by ring]
  rw [integral_add hw hv,integral_sub hm.integrable_sq hu,integral_const_mul,integral_const_mul,
    gaussian_second]
  ring

theorem word_formula {lam : ℝ} (hl : 0 ≤ lam) (σ : ℝ) {R : ℝ} (hR : 0 ≤ R) (a : ℝ → ℝ) :
    let y := encode R a
    (reduced lam σ y).toReal =
      (1+lam)*(∫ s, (y s)^2 ∂normal) - 2*lam*σ*(∫ s, s*y s ∂normal) + lam*σ^2 -
        constant * ∫ z, (first y z)^2 / mass y z := by
  have hm := (encode_mono R a).measurable
  exact cost_formula hl σ hm (MemLp.of_bound hm.aestronglyMeasurable R
    (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact abs_le.mpr (encode_mem hR a s)))

end Witsenhausen

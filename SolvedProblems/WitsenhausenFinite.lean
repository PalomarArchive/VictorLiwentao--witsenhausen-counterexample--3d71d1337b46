module
public import SolvedProblems.WitsenhausenInverse

/-! Finiteness of the infimum and uniqueness of the decoder up to
Lebesgue null sets, without any a priori bound on a competitor. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem value_le (lam σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    value lam σ ≤ reduced lam σ f := by
  rw [value_eq_reduced]
  exact iInf_le _ (⟨f,hf⟩ : Policy)

theorem reduced_finite (lam σ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (h : MemLp f 2 normal) :
    reduced lam σ f ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (best_decoder lam σ hf (measurable_const (a := (0:ℝ))))
  have hσ : MemLp (fun s => σ*s) 2 normal :=
    (memLp_id_gaussianReal' 2 (by norm_num)).const_mul σ
  have h₁ := (h.sub hσ).integrable_sq.lintegral_lt_top.ne
  have h₂ := h.integrable_sq.lintegral_lt_top.ne
  unfold cost estimation
  simp only [sub_zero,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁,h₂⟩

theorem value_finite (lam σ : ℝ) : value lam σ ≠ ⊤ :=
  ne_top_of_le_ne_top (reduced_finite lam σ measurable_const (memLp_const (0:ℝ)))
    (value_le _ _ measurable_const)

theorem encoder_finite (lam σ R : ℝ) (hR : 0 ≤ R) (a : ℝ → ℝ) :
    reduced lam σ (encode R a) ≠ ⊤ := by
  have h := (encode_mono R a).measurable
  apply reduced_finite lam σ h
  exact MemLp.of_bound h.aestronglyMeasurable R (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs]; exact abs_le.mpr (encode_mem hR a s))

theorem decoder_unique {lam σ : ℝ} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) : g =ᵐ[volume] bayes f := by
  have he := le_antisymm ((best_decoder lam σ hf hg).trans_eq opt) (value_le lam σ hf)
  let d := fun z => ENNReal.ofReal (constant * ((g z - bayes f z)^2 * mass f z))
  have hm : StronglyMeasurable (mass f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have hd : Measurable d := by
    have := hm.measurable
    have := measurable_bayes hf
    unfold d
    fun_prop
  have hz : ∫⁻ z, d z = 0 := by
    apply (ENNReal.add_right_inj (value_finite lam σ)).mp
    rw [add_zero,← he]
    have hc : reduced lam σ f + ∫⁻ z, d z = cost lam σ f g := by
      unfold reduced cost
      rw [estimation_split hf hg,add_assoc]
    exact hc.trans (opt.trans he.symm)
  filter_upwards [(lintegral_eq_zero_iff hd).mp hz] with z hz'
  by_contra hne
  have hpos : 0 < d z := ENNReal.ofReal_pos.mpr
    (mul_pos constant_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mass_pos hf z)))
  exact hpos.ne' hz'

end Witsenhausen

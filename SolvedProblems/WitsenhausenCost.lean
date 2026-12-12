module
public import SolvedProblems.WitsenhausenBayes

/-! Bayes reduction on the actual product law of the two independent
standard normal random variables, over all measurable real policies. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory
open scoped ENNReal

def estimation (f g : ℝ → ℝ) :=
  ∫⁻ s, ∫⁻ n, ENNReal.ofReal ((f s - g (f s + n))^2) ∂normal ∂normal

def cost (lam σ : ℝ) (f g : ℝ → ℝ) :=
  ENNReal.ofReal lam * (∫⁻ s, ENNReal.ofReal ((f s - σ*s)^2) ∂normal) + estimation f g

def reduced (lam σ : ℝ) (f : ℝ → ℝ) := cost lam σ f (bayes f)
def value (lam σ : ℝ) := ⨅ f : Policy, ⨅ g : Policy, cost lam σ f.val g.val

def constant : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

theorem constant_pos : 0 < constant := by unfold constant; positivity

theorem translated_loss {g : ℝ → ℝ} (hg : Measurable g) (y : ℝ) :
    (∫⁻ n, ENNReal.ofReal ((y - g (y+n))^2) ∂normal) =
      ∫⁻ z, ENNReal.ofReal (constant * ((y-g z)^2 * kernel z y)) := by
  have h : Measurable (fun z => ENNReal.ofReal ((y - g z)^2)) := by fun_prop
  unfold normal
  rw [←lintegral_map h (show Measurable (fun n : ℝ => y + n) by fun_prop), gaussianReal_map_const_add,
    zero_add, gaussianReal_of_var_ne_zero y (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) h]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply,gaussianPDF,←ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  simp only [
    gaussianPDFReal,NNReal.coe_one,mul_one,constant,kernel,neg_div]
  ring_nf

theorem estimation_eq {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    estimation f g = ∫⁻ z, ENNReal.ofReal (constant * loss f z (g z)) := by
  unfold estimation
  simp_rw [translated_loss hg]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry kernel; fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [loss, ←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    ((int_loss hf z (g z)).const_mul constant) (ae_of_all _ fun s =>
      mul_nonneg constant_pos.le (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le))]

/-- The excess risk is exactly the squared decoder error under the
observation law, even for an arbitrary Borel competitor of infinite risk. -/
theorem estimation_split {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    estimation f g = estimation f (bayes f) +
      ∫⁻ z, ENNReal.ofReal (constant * ((g z - bayes f z)^2 * mass f z)) := by
  have hm : StronglyMeasurable (mass f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have hb := measurable_bayes hf
  have hmeas : Measurable (fun z => ENNReal.ofReal (constant * ((g z - bayes f z)^2 * mass f z))) := by
    have := hm.measurable
    fun_prop
  rw [estimation_eq hf hg,estimation_eq hf hb, ←lintegral_add_right _ hmeas]
  apply lintegral_congr
  intro z
  have nn : 0 ≤ loss f z (bayes f z) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (kernel_pos _ _).le
  rw [loss_decomposition hf z (g z),mul_add, ENNReal.ofReal_add
    (mul_nonneg constant_pos.le nn)
    (mul_nonneg constant_pos.le (mul_nonneg (sq_nonneg _) (mass_pos hf z).le))]

theorem best_decoder (lam σ : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    reduced lam σ f ≤ cost lam σ f g := by
  unfold reduced cost
  exact add_le_add le_rfl ((estimation_split hf hg).symm ▸ le_self_add)

theorem value_eq_reduced (lam σ : ℝ) :
    value lam σ = ⨅ f : Policy, reduced lam σ f.val := by
  apply le_antisymm
  · refine le_iInf fun f => iInf_le_of_le f ?_
    exact iInf_le _ (⟨bayes f.val,measurable_bayes f.property⟩ : Policy)
  · exact le_iInf fun f => le_iInf fun g => iInf_le_of_le f
      (best_decoder lam σ f.property g.property)
end Witsenhausen

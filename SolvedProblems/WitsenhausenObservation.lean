module
public import SolvedProblems.WitsenhausenDenominator

/-! Integrating pointwise quotient errors under the observation law.
The estimate includes the discarded, unbounded part of the real line. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

theorem translated_test {v : ℝ → ℝ} (hv : Measurable v) (y : ℝ) :
    (∫⁻ n, ENNReal.ofReal (v (y+n)) ∂normal) =
      ∫⁻ z, ENNReal.ofReal (constant * kernel z y * v z) := by
  have h : Measurable (fun z => ENNReal.ofReal (v z)) := ENNReal.measurable_ofReal.comp hv
  unfold normal
  rw [←lintegral_map h (show Measurable (fun n : ℝ => y+n) by fun_prop),gaussianReal_map_const_add,
    zero_add,gaussianReal_of_var_ne_zero y (by norm_num),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) h]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply,gaussianPDF,
    gaussianPDFReal,NNReal.coe_one,mul_one,constant,kernel,neg_div]
  rw [←ENNReal.ofReal_mul (by positivity)]

theorem observation_law {v f : ℝ → ℝ} (hf : Measurable f) (hv : Measurable v)
    (hn : ∀ t, 0 ≤ v t) :
    (∫⁻ z, ENNReal.ofReal (constant * mass f z * v z)) =
      ∫⁻ s, ∫⁻ n, ENNReal.ofReal (v (f s+n)) ∂normal ∂normal := by
  simp_rw [translated_test hv]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry kernel; fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [mass,←integral_const_mul,←integral_mul_const,ofReal_integral_eq_lintegral_ofReal
    (((int_kernel hf z).const_mul _).mul_const _) (ae_of_all _ fun s =>
      mul_nonneg (mul_nonneg constant_pos.le (kernel_pos _ _).le) (hn z))]

/-- Error propagation for any quantity bounded by a multiple of p on
the window and a possibly different multiple of p off the window. -/
theorem integrate_mass_bound {f e : ℝ → ℝ} {R K L : ℝ} (hf : Measurable f)
    (hR : ∀ s, |f s| ≤ R) (he : Measurable e) (hK : 0 ≤ K) (hL : 0 ≤ L) (B n : ℕ)
    (hin : ∀ z, |z| ≤ R + 16*height B n → |e z| ≤ K * mass f z)
    (hout : ∀ z, R + 16*height B n < |z| → |e z| ≤ L * mass f z) :
    Integrable e ∧ constant * (∫ z, |e z|) ≤ K + L*(2*tau B n^124) := by
  let k : ℝ := height B n
  let v (z : ℝ) := if |z| ≤ R+16*k then K else L
  have vm : Measurable v := Measurable.ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_const measurable_const
  have vn (z : ℝ) : 0 ≤ v z := by unfold v; split <;> assumption
  let F (z : ℝ) := constant * |e z|
  have Fm : Measurable F := measurable_const.mul (continuous_abs.measurable.comp he)
  have Fn (z : ℝ) : 0 ≤ F z := mul_nonneg constant_pos.le (abs_nonneg _)
  have bound (z : ℝ) : F z ≤ constant * mass f z * v z := by
    rw [mul_assoc constant]
    apply mul_le_mul_of_nonneg_left _ constant_pos.le
    rw [mul_comm (mass f z)]
    unfold v
    split
    · exact hin z (by assumption)
    · exact hout z (lt_of_not_ge (by assumption))
  have tail (s t : ℝ) : v (f s+t) ≤ K + L*tailMajor k t := by
    unfold v
    split
    · exact le_add_of_nonneg_right (mul_nonneg hL (tailMajor_nn k t))
    next h =>
      have ht : 16*k ≤ |t| := by linarith [abs_add_le (f s) t,hR s]
      have hh := tailMajor_dominates (height_large B n).1 ht
      exact le_add_of_nonneg_of_le hK (le_mul_of_one_le_right hL
        (by nlinarith [abs_nonneg t] : 1 ≤ (1+|t|)^2) |>.trans (mul_le_mul_of_nonneg_left hh hL))
  have hi : Integrable (fun t => K + L*tailMajor k t) normal :=
    (integrable_const _).add ((integrable_tailMajor k).const_mul _)
  have hn (t : ℝ) := add_nonneg hK (mul_nonneg hL (tailMajor_nn k t))
  have hb : (∫⁻ z, ENNReal.ofReal (F z)) ≤ ENNReal.ofReal (K + L*(2*tau B n^124)) := by
    apply le_trans (lintegral_mono (μ := volume) (fun z => ENNReal.ofReal_le_ofReal (bound z)))
    rw [observation_law hf vm vn]
    apply le_trans (lintegral_mono (μ := normal) (fun s =>
      lintegral_mono (μ := normal) (fun t => ENNReal.ofReal_le_ofReal (tail s t))))
    rw [lintegral_const,measure_univ,mul_one,←ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ hn),integral_add (integrable_const _) ((integrable_tailMajor k).const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (integral_tailMajor B n) hL))
  have hF : Integrable F :=
    ⟨Fm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ Fn)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  constructor
  · apply (hF.const_mul constant⁻¹).mono' he.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖e z‖ ≤ constant⁻¹ * (constant * |e z|)
      rw [Real.norm_eq_abs,inv_mul_cancel_left₀ constant_pos.ne']
  · rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ Fn),
      ENNReal.ofReal_le_ofReal_iff (by have := tau_pos B n; positivity)] at hb
    simpa only [F,integral_const_mul] using hb

end Witsenhausen

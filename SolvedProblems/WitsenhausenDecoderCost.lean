module
public import SolvedProblems.WitsenhausenDecoder

/-! The cost of the rational decoder is bounded in extended nonnegative
reals to rule out spurious bounds on a divergent expectation. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Grid MeasureTheory Set
open scoped ENNReal

variable {B n : ℕ} {lam σ c : ℝ} {a : ℝ → ℝ}

theorem decoder_cost (box : ParameterBox lam σ B) (ha : Admissible B n a)
    (hc : |c-constant| ≤ rho (width B n)) (hq : RatVal c) :
    cost lam σ (encode (radius B n) a) (finiteDecoder B n c a) ≤
      reduced lam σ (encode (radius B n) a) + ENNReal.ofReal (tau B n^58) := by
  let f := encode (radius B n) a
  let g := finiteDecoder B n c a
  let e (z : ℝ) := (g z-bayes f z)^2 * mass f z
  let R := radius B n
  let δ := 2*(R+1)*tau B n^60
  have hr : 0 < R := by
    have : 64 ≤ R := (radius_large box (radius_bounds box n).1).1
    linarith
  have hf : Measurable f := (encode_mono _ _).measurable
  have hg : Measurable g := decoder_measurable hr ha hq
  have hF : ∀ s, |f s| ≤ R := fun s => abs_le.mpr (encode_mem hr.le _ s)
  have hM : StronglyMeasurable (mass f) :=
    StronglyMeasurable.integral_prod_right (f := fun z s => kernel z (f s))
      (by unfold Function.uncurry kernel; fun_prop)
  have he : Measurable e := ((hg.sub (measurable_bayes hf)).pow_const 2).mul hM.measurable
  have he₀ (z : ℝ) : 0 ≤ e z := mul_nonneg (sq_nonneg _) (mass_pos hf z).le
  have bound (z d : ℝ) (hd : |g z-bayes f z| ≤ d) : |e z| ≤ d^2*mass f z := by
    rw [abs_of_nonneg (he₀ z)]
    apply mul_le_mul_of_nonneg_right _ (mass_pos hf z).le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hin (z : ℝ) (hz : |z| ≤ scoreRadius B n) : |e z| ≤ δ^2*mass f z :=
    bound z δ (decoder_error ha hc hz).2
  have hout (z : ℝ) (hz : scoreRadius B n < |z|) : |e z| ≤ R^2*mass f z := by
    apply bound
    have hz' : g z = 0 := by simp [g,finiteDecoder,hz.not_ge]
    rw [hz',zero_sub,abs_neg,bayes,abs_div,abs_of_pos (mass_pos hf z),
      div_le_iff₀ (mass_pos hf z)]
    exact first_bound hr.le _ _
  obtain ⟨hint,hbound⟩ := integrate_mass_bound hf hF he (sq_nonneg δ) (sq_nonneg R) B n hin hout
  have hlim := hbound.trans (decoder_scale box n)
  simp_rw [abs_of_nonneg (he₀ _)] at hlim
  unfold reduced cost
  rw [estimation_split hf hg,←add_assoc]
  apply add_le_add le_rfl
  change (∫⁻ z, ENNReal.ofReal (constant * e z)) ≤ _
  rw [←ofReal_integral_eq_lintegral_ofReal (hint.const_mul constant)
    (ae_of_all _ fun z => mul_nonneg constant_pos.le (he₀ z)),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal hlim

end Witsenhausen.Score

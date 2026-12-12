module
public import SolvedProblems.WitsenhausenScoreError
public import SolvedProblems.WitsenhausenFormula

/-! Accuracy of the numerical expression specified in Lemma 4.1.
Polynomial integrals are represented here by their real denotations. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid

def score (B n : ℕ) (l s c : ℝ) (a : ℝ → ℝ) : ℝ :=
  combine l s (second (width B n) (radius B n) c a) (cross (width B n) (radius B n) c a)
    (c*(∫ z, integrand B n c a z))

variable {lam σ c l s : ℝ} {B n : ℕ} {a : ℝ → ℝ}

theorem bounded_second {R : ℝ} (hr : 0 ≤ R) (a : ℝ → ℝ) :
    |∫ t, (encode R a t)^2 ∂normal| ≤ R^2 := by
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := R^2) ?_).trans (by rw [probReal_univ,mul_one])
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (encode_mem hr a t)) _

theorem bounded_cross {R : ℝ} (hr : 64 ≤ R) (h : MonotoneOn a (Icc (-R) R)) :
    |∫ t, t*encode R a t ∂normal| ≤ R^2 := by
  rw [layer_cross (by linarith) h,←Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const (C := 1)
    (by rw [Real.volume_Icc]; finiteness) ?_)
  · rw [Real.volume_real_Icc,max_eq_left (by linarith)]
    nlinarith
  intro t _
  rw [Real.norm_eq_abs,density,abs_mul,abs_of_pos constant_pos,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right constant_pos.le (Real.exp_le_one_iff.mpr
    (by nlinarith [sq_nonneg (a t)]))).trans constant_le

theorem bounded_posterior {R : ℝ} (hr : 0 ≤ R) (a : ℝ → ℝ) :
    |constant * (∫ z, posteriorTerm (encode R a) z)| ≤ R^2 := by
  have hm := (encode_mono R a).measurable
  have hp : 0 ≤ ∫ z, posteriorTerm (encode R a) z := integral_nonneg fun z =>
    div_nonneg (sq_nonneg _) (mass_pos hm z).le
  rw [abs_of_nonneg (mul_nonneg constant_pos.le hp)]
  have hy : MemLp (encode R a) 2 normal := MemLp.of_bound hm.aestronglyMeasurable R
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact abs_le.mpr (encode_mem hr a t))
  have h₁ := estimation_formula hm hy
  have h₂ := (le_abs_self _).trans (bounded_second hr a)
  unfold posteriorTerm
  linarith [ENNReal.toReal_nonneg (a := estimation (encode R a) (bayes (encode R a)))]

theorem constant_lower : 1/4 ≤ constant := by
  rw [constant,←one_div]
  exact one_div_le_one_div_of_le (by positivity)
    ((Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩)

theorem rounded_quotient (h : ParameterBox lam σ B) (ha : Admissible B n a)
    (hc : |c-constant| ≤ rho (width B n)) :
    |c * (∫ z, integrand B n c a z) -
      constant * (∫ z, posteriorTerm (encode (radius B n) a) z)| ≤
        5 * radius B n^2 * tau B n^32 := by
  let R := radius B n
  let e := tau B n^32
  let q := ∫ z, integrand B n c a z
  let p := constant * (∫ z, posteriorTerm (encode R a) z)
  have hr : 64 ≤ R := (radius_large h (radius_bounds h n).1).1
  have hp : |p| ≤ R^2 := bounded_posterior (by linarith : 0 ≤ R) a
  have hq : |constant*q - p| ≤ e :=
    (quotient_estimate h ha hc).2.trans (tau_pow _ _ (by decide))
  have h0 : 0 ≤ e := pow_nonneg (tau_pos _ _).le _
  have h1 : e ≤ 1 := pow_le_one₀ (tau_pos _ _).le (by linarith [tau_le B n])
  have h2 : |q| ≤ 4*(R^2+1) := by
    have he := abs_sub_le (constant*q) p 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos constant_pos] at he
    linarith [mul_le_mul_of_nonneg_right constant_lower (abs_nonneg q)]
  have h3 : |c-constant| ≤ e := (hc.trans (rho_small B n)).trans (tau_pow _ _ (by decide))
  change |c*q-p| ≤ 5*R^2*e
  apply (abs_sub_le (c*q) (constant*q) p).trans
  rw [←sub_mul,abs_mul]
  apply (add_le_add (mul_le_mul h3 h2 (abs_nonneg _) h0) hq).trans
  linarith [mul_le_mul_of_nonneg_right (show 5 ≤ R^2 by nlinarith) h0]

theorem score_error (h : ParameterBox lam σ B) (ha : Admissible B n a)
    (hc : |c-constant| ≤ rho (width B n))
    (hl : |l-lam| ≤ tau B n^32) (hs : |s-σ| ≤ tau B n^32) :
    |score B n l s c a - risk lam σ B n a| ≤ tau B n^16 := by
  obtain ⟨hr,hb⟩ := radius_large h (radius_bounds h n).1
  have hr' : 0 ≤ radius B n := by linarith
  have ht : tau B n^32 ≤ 1 := pow_le_one₀ (tau_pos _ _).le (by linarith [tau_le B n])
  have he : tau B n^32 ≤ radius B n := by linarith
  have he' : tau B n^32 ≤ radius B n^2 := by nlinarith
  have hw := full_window ha hc
  have he₁ := (budget_small B n).trans (tau_pow B n (show 32 ≤ 60 by decide))
  have h₁ := Pair.of_error (show |lam| ≤ radius B n by
    rw [abs_of_pos h.lam_pos]; exact h.lam_hi.trans hb) hl he
  have h₂ := Pair.of_error (show |σ| ≤ radius B n by
    rw [abs_of_pos h.sigma]; exact h.sigma_hi.trans hb) hs he
  have hu := Pair.of_error (bounded_second hr' a) (hw.second_error.trans he₁) he'
  have hv := Pair.of_error (bounded_cross hr hw.mono) (hw.cross_error.trans he₁) he'
  rw [risk,word_formula h.lam_pos.le σ hr' a]
  exact (combine_bound hr (pow_nonneg (tau_pos B n).le _) h₁ h₂ hu hv
    (rounded_quotient h ha hc)).trans (final_scale hr)

end Witsenhausen.Score

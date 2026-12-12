module
public import SolvedProblems.WitsenhausenPerturb

/-! The final two conclusions of Proposition 3.1 follow from its first
estimate for any measurable monotone threshold on the prescribed window. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set Filter
open scoped ENNReal

variable {lam σ : ℝ} {B : ℕ} {f g b a : ℝ → ℝ}

theorem radius_bounds (h : ParameterBox lam σ B) (n : ℕ) :
    32*(B:ℝ)^2 ≤ radius B n ∧ 16*(height B n : ℝ) ≤ radius B n := by
  have hh := (height_large B n).1
  unfold radius
  constructor
  · exact le_mul_of_one_le_right (by positivity) (by linarith)
  · exact mul_le_mul_of_nonneg_right (by nlinarith [h.size]) (by positivity)

theorem cost_scale (h : ParameterBox lam σ B) (n : ℕ) :
    radius B n^12 * (2*radius B n*tau B n^60 + 2*tau B n^124) ≤ tau B n^26 := by
  have hr := (radius_large h (radius_bounds h n).1).1
  have hp := tau_pos B n
  have ht := tau_small B n
  let R := radius B n
  let t := tau B n
  have h1 : 1 ≤ R := by unfold R; linarith
  have h2 : 0 ≤ R := zero_le_one.trans h1
  have h3 : t^124 ≤ R*t^60 := (tau_pow B n (show 60 ≤ 124 by decide)).trans
    (le_mul_of_one_le_left (pow_nonneg hp.le _) h1)
  have hm : (R*t)^13 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg h2 hp.le) (radius_scale B n) 13
  have ht' : t^21 ≤ 1/4 := (tau_pow B n (show 1 ≤ 21 by decide)).trans (by rwa [pow_one])
  have h4 : 4*(R*t)^13*t^21 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le 21)]
  calc
    _ ≤ R^12 * (2*R*t^60+2*(R*t^60)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h2 _)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num))
    _ = (4*(R*t)^13*t^21) * t^26 := by ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hp.le _) h4

theorem compare_integrated_action (hl : 0 < lam) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ)
    {y E : ℝ → ℝ} (hy : Measurable y) (hint : Integrable E normal) (hE : Measurable E)
    (hn : ∀ s, 0 ≤ E s)
    (hc : ∀ᵐ s ∂normal, action lam σ (bayes f) s (y s) ≤
      action lam σ (bayes f) s (f s) + ENNReal.ofReal (E s)) :
    (reduced lam σ y).toReal ≤ (value lam σ).toReal + ∫ s, E s ∂normal := by
  have ho := le_antisymm ((best_decoder lam σ hf hg).trans_eq opt) (value_le _ _ hf)
  have he := (best_decoder lam σ hy (measurable_bayes hf)).trans
    ((action_cost hl σ hy (bayes f)).le.trans (lintegral_mono_ae hc))
  rw [lintegral_add_right _ (show Measurable (fun s => ENNReal.ofReal (E s)) from ENNReal.measurable_ofReal.comp hE),
    ← action_cost hl σ hf (bayes f),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hn)] at he
  change reduced lam σ y ≤ reduced lam σ f + _ at he
  rw [ho] at he
  apply le_trans (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨value_finite _ _,ENNReal.ofReal_ne_top⟩) he)
  rw [ENNReal.toReal_add (value_finite _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (integral_nonneg hn)]

theorem cost_approximation (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) (ha : Measurable a) (hma : MonotoneOn a (Icc (-radius B n) (radius B n)))
    (he : ∀ t ∈ Icc (-radius B n) (radius B n), |a t - b t| ≤ tau B n^60) :
    0 ≤ risk lam σ B n a - (value lam σ).toReal ∧
      risk lam σ B n a - (value lam σ).toReal ≤ tau B n^26 := by
  refine ⟨sub_nonneg.mpr (risk_ge _ _ _ _ _),?_⟩
  rw [sub_le_iff_le_add',risk]
  let R := radius B n
  let k : ℝ := height B n
  obtain ⟨hr,hk⟩ := radius_bounds h n
  have hR : 0 ≤ R := by unfold R radius; positivity
  obtain ⟨h₁,h₂⟩ := height_large B n
  obtain ⟨hm,hh⟩ := optimal_clip h hf hg opt hu h₁ h₂
  let d (s : ℝ) := |encode R a s - encode R b s|
  let E (s : ℝ) := R^12*(d s + tailMajor k s)
  have ha' := (encode_mono R a).measurable
  have hb' := (encode_mono R b).measurable
  have hi : Integrable d normal := ((encode_Lp hR a).sub
    (encode_Lp hR b)).integrable (by norm_num) |>.abs
  have hint : Integrable E normal := (hi.add (integrable_tailMajor k)).const_mul _
  have hmeas : Measurable E := by unfold E d tailMajor; fun_prop
  have hn (s : ℝ) : 0 ≤ E s :=
    mul_nonneg (by positivity) (add_nonneg (abs_nonneg _) (tailMajor_nn k s))
  have hcost : (∫ s, E s ∂normal) ≤ tau B n^26 := by
    unfold E
    rw [integral_const_mul,integral_add hi (integrable_tailMajor k)]
    apply le_trans _ (cost_scale h n)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (area_bound hR ha hm.measurable hma (hm.monotoneOn _) he)
      (integral_tailMajor B n)
  apply le_trans _ (add_le_add le_rfl hcost)
  apply compare_integrated_action h.lam_pos hf hg opt ha' hint hmeas hn
  filter_upwards [hh] with s hs
  have hfin (t : ℝ) : action lam σ (bayes f) s t ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,noise_finite h.lam_pos h.sigma hf opt t⟩
  rw [←ENNReal.toReal_le_toReal (hfin _) (ENNReal.add_ne_top.mpr
    ⟨hfin _,ENNReal.ofReal_ne_top⟩), ENNReal.toReal_add (hfin _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hn s)]
  have hy : |encode R a s| ≤ R := abs_le.mpr (encode_mem hR a s)
  by_cases hsmall : |s| ≤ 16*k
  · have heq : encode R b s = f s := (hs.2 hsmall).2
    apply le_trans (action_window h hf opt hr (hsmall.trans hk) (hs.2 hsmall).1 hy)
    apply add_le_add le_rfl
    unfold E d
    rw [heq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tailMajor_nn k s)) (by positivity)
  · apply le_add_of_nonneg_of_le ENNReal.toReal_nonneg
    apply (action_bounded h hf opt hr s hy).trans
    exact mul_le_mul_of_nonneg_left ((tailMajor_dominates h₁ (le_of_not_ge hsmall)).trans
      (le_add_of_nonneg_left (abs_nonneg _))) (by positivity)

end Witsenhausen

module
public import SolvedProblems.WitsenhausenGrowth

/-! Quantitative growth of every optimal inverse threshold. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set Filter

variable {lam σ B : ℝ} {f g b : ℝ → ℝ}

theorem normal_Iic_injective : Function.Injective (fun x : ℝ => normal (Iic x)) := by
  have strict : StrictMono (fun x : ℝ => normal (Iic x)) := by
    intro x y h
    apply lt_of_not_ge
    intro bad
    have he := ae_eq_of_subset_of_measure_ge (Iic_subset_Iic.mpr h.le) bad
      measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)
    obtain ⟨s,hs,heq⟩ := dense_ae he h
    exact hs.1.not_ge (show s ∈ Iic x from Eq.mpr heq (show s ∈ Iic y from hs.2.le))
  exact strict.injective

theorem optimal_tilt_threshold (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f)
    (hg : Measurable g) (opt : cost lam σ f g = value lam σ)
    (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) :
    ∃ r, Tilts (normalized lam σ (bayes f)) r ∧ threshold r = b := by
  obtain ⟨r,he,hr⟩ := optimal_response hl hs hf opt hg
  have h := hr.tilts hl hs (measurable_bayes hf) (noise_finite hl hs hf opt)
  refine ⟨r,h,?_⟩
  funext t
  apply normal_Iic_injective
  change normal (Iic _) = normal (Iic _)
  rw [←hu,← measure_congr ((threshold_spec h.strict.monotone h.unbounded).2.2 t)]
  apply measure_congr
  filter_upwards [he] with s hs'
  simp [hs']

theorem Tilts.quadratic_lower {r H : ℝ → ℝ} (h : Tilts H r) (hs : 0 < σ)
    (hH : ∀ t, t^2/(2*σ) ≤ H t) (t : ℝ) : t^2/(2*σ) ≤ minorant H r t := by
  let L := fun x : ℝ => (2*t*x-t^2)/(2*σ)
  have hc : ConvexOn ℝ univ L := by
    refine ⟨convex_univ,fun x _ y _ a b _ _ hab => ?_⟩
    simp only [L,smul_eq_mul]
    have : (a+b)*t^2 = t^2 := by rw [hab,one_mul]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hl : L ≤ H := by
    intro x
    exact le_trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x-t)]
      : 2*t*x-t^2 ≤ x^2) (by positivity)) (hH x)
  have eq : t^2/(2*σ) = L t := by unfold L; ring
  exact eq.le.trans (h.greatest.2 (show L ∈ _ from ⟨hc,hl⟩) t)

/-- Both inequalities (bgrowth), including at the endpoints of skipped
intervals. The parameter box can be real, so integer boxes are included. -/
theorem threshold_growth (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) :
    (∀ R : ℝ, 32*B^2 ≤ R → ∀ t, |t| ≤ R → |b t| ≤ 9*(32*B^4)*R) ∧
    (∀ t, t*b t ≥ t^2/(2*B)-32*B^4) := by
  have hl := h.lam_pos
  have hs := h.sigma
  have hb := h.pos
  obtain ⟨r,hr,rfl⟩ := optimal_tilt_threshold hl hs hf hg opt hu
  let H := normalized lam σ (bayes f)
  have lower (t : ℝ) : t^2/(2*σ) ≤ minorant H r t :=
    hr.quadratic_lower hs (normalized_lower hl hs _) t
  have upper (t : ℝ) : minorant H r t ≤ 32*B^4*(1+|t|)^2 :=
    (hr.below t).trans (normalized_upper h hf opt t)
  constructor
  · intro R hR t ht
    have h1 : 1 ≤ R := by nlinarith [h.size]
    have hp : 0 < R := by linarith
    have hn : 0 ≤ minorant H r t := (show 0 ≤ t^2/(2*σ) by positivity).trans (lower t)
    have hc : 32*B^4*(1+|2*R|)^2 ≤ 9*(32*B^4)*R*R := by
      rw [abs_of_pos (by positivity)]
      have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*R)
        (show 1+2*R ≤ 3*R by linarith) 2
      linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 32*B^4 by positivity)]
    have right := (hr.support t (2*R)).trans ((upper _).trans hc)
    have left := (hr.support t (-(2*R))).trans (upper _)
    rw [abs_neg] at left
    have hh := left.trans hc
    rw [abs_le] at ht ⊢
    constructor
    · by_contra! bad
      have hneg : threshold r t ≤ 0 := by linarith [show 0 ≤ 9*(32*B^4)*R by positivity]
      linarith [mul_lt_mul_of_pos_right bad hp,
        mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ R+t by linarith)]
    · by_contra! bad
      have hpos : 0 ≤ threshold r t := by linarith [show 0 ≤ 9*(32*B^4)*R by positivity]
      linarith [mul_lt_mul_of_pos_right bad hp,
        mul_nonneg hpos (show 0 ≤ R-t by linarith)]
  · intro t
    have hlow := (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity : 0 < 2*σ)
      (mul_le_mul_of_nonneg_left h.sigma_hi (by norm_num : (0:ℝ) ≤ 2))).trans (lower t)
    have high := (hr.support t 0).trans (upper 0)
    rw [abs_zero,add_zero,one_pow,mul_one] at high
    linarith

end Witsenhausen

module
public import SolvedProblems.WitsenhausenThreshold
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Area comparison of inverse thresholds in Proposition 3.1.
The identity itself uses the nesting of initial intervals. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

def cdf (x : ℝ) := normal.real (Iic x)
def bit (x y : ℝ) := if x < y then (1:ℝ) else 0

theorem cdf_change {x y : ℝ} (h : x ≤ y) : cdf y - cdf x = normal.real (Ioc x y) := by
  unfold cdf
  rw [←measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic,Iic_sdiff_Iic]

theorem cdf_lipschitz (x y : ℝ) : |cdf x - cdf y| ≤ |x - y| := by
  wlog h : x ≤ y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  rw [abs_sub_comm, cdf_change h,abs_of_nonneg measureReal_nonneg,
    abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
  unfold Measure.real normal
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _)]
  have hu : gaussianPDFReal 0 1 ≤ fun _ => (1:ℝ) := by
    intro z
    change _ ≤ (1:ℝ)
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one]
    apply le_trans (mul_le_of_le_one_left (Real.exp_pos _).le _) (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
    exact inv_le_one_of_one_le₀ ((Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by linarith [Real.pi_gt_three]))
  apply le_trans (integral_mono (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_const 1) hu)
  rw [setIntegral_const, Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,mul_one]

theorem bit_abs (x y : ℝ) :
    (∫ s, |bit x s - bit y s| ∂normal) = |cdf x - cdf y| := by
  wlog h : x ≤ y
  · simp_rw [abs_sub_comm (bit x _),abs_sub_comm (cdf x)]
    exact this y x (le_of_not_ge h)
  rw [abs_sub_comm (cdf x),cdf_change h,abs_of_nonneg measureReal_nonneg,
    ← integral_indicator_one measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  by_cases hs : x < s
  · by_cases hu : y < s
    · simp [bit,hs,hu,hu.not_ge]
    · simp [bit,hs,hu,le_of_not_gt hu]
  · simp [bit,hs,show ¬y < s from fun hi => hs (h.trans_lt hi)]

variable {R : ℝ} {a b : ℝ → ℝ}

theorem bit_meas {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => bit (f x) (g x) :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const

theorem int_bit (ha : Measurable a) (s : ℝ) :
    IntegrableOn (fun t => bit (a t) s) (Icc (-R) R) := by
  apply Integrable.of_bound (bit_meas ha measurable_const).aestronglyMeasurable 1
  exact ae_of_all _ fun t => by unfold bit; split <;> simp

theorem encode_diff (ha : Measurable a) (hb : Measurable b) (s : ℝ) :
    encode R a s - encode R b s =
      ∫ t in Icc (-R) R, bit (a t) s - bit (b t) s := by
  rw [encode_eq _ _ ha,encode_eq _ _ hb,add_sub_add_left_eq_sub,
    integral_sub (int_bit ha s) (int_bit hb s)]
  simp [bit,Set.indicator]

theorem absolute_diff (ha : Measurable a) (hb : Measurable b)
    (ma : MonotoneOn a (Icc (-R) R)) (mb : MonotoneOn b (Icc (-R) R)) (s : ℝ) :
    |encode R a s - encode R b s| =
      ∫ t in Icc (-R) R, |bit (a t) s - bit (b t) s| := by
  rw [encode_diff ha hb]
  have aux {u v : ℝ → ℝ} (h : ∀ t ∈ Icc (-R) R, bit (u t) s ≤ bit (v t) s) :
      |∫ t in Icc (-R) R, bit (u t) s - bit (v t) s| =
        ∫ t in Icc (-R) R, |bit (u t) s - bit (v t) s| := by
    have hn : (fun t => bit (u t) s - bit (v t) s) ≤ᵐ[volume.restrict (Icc (-R) R)] 0 :=
      (ae_restrict_mem measurableSet_Icc).mono fun t ht => sub_nonpos.mpr (h t ht)
    rw [abs_of_nonpos (integral_nonpos_of_ae hn),←integral_neg]
    exact integral_congr_ae (hn.mono fun _ h => (abs_of_nonpos h).symm)
  by_cases h : ∀ t ∈ Icc (-R) R, bit (a t) s ≤ bit (b t) s
  · exact aux h
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  have ha' : a x < s := by by_contra h'; simp [bit,h'] at h; split at h <;> norm_num at h
  have hb' : ¬ b x < s := by intro h'; simp [bit,ha',h'] at h
  have hv (t : ℝ) (ht : t ∈ Icc (-R) R) : bit (b t) s ≤ bit (a t) s := by
    rcases le_total t x with hl|hl
    · simp [bit,(ma ht hx hl).trans_lt ha']; split <;> norm_num
    · have hh : ¬ b t < s := fun he => hb' ((mb hx ht hl).trans_lt he)
      simp [bit,hh]; split <;> norm_num
  simp_rw [show ∀ t, bit (a t) s - bit (b t) s = -(bit (b t) s - bit (a t) s) by
    intro t; ring,integral_neg,abs_neg]
  exact aux hv

theorem area (ha : Measurable a) (hb : Measurable b)
    (ma : MonotoneOn a (Icc (-R) R)) (mb : MonotoneOn b (Icc (-R) R)) :
    (∫ s, |encode R a s - encode R b s| ∂normal) =
      ∫ t in Icc (-R) R, |cdf (a t) - cdf (b t)| := by
  have hi : Integrable (Function.uncurry (fun s t => |bit (a t) s - bit (b t) s|))
      (normal.prod (volume.restrict (Icc (-R) R))) := by
    apply Integrable.of_bound
      ((continuous_abs.measurable.comp ((bit_meas (ha.comp measurable_snd) measurable_fst).sub
        (bit_meas (hb.comp measurable_snd) measurable_fst))).aestronglyMeasurable) 1
    exact ae_of_all _ fun x => by
      simp only [Function.comp_apply,Pi.sub_apply,bit]; split <;> split <;> norm_num
  simp_rw [absolute_diff ha hb ma mb]
  rw [integral_integral_swap hi]
  simp_rw [bit_abs]

theorem area_bound (hR : 0 ≤ R) (ha : Measurable a) (hb : Measurable b)
    (ma : MonotoneOn a (Icc (-R) R)) (mb : MonotoneOn b (Icc (-R) R))
    {ε : ℝ} (he : ∀ t ∈ Icc (-R) R, |a t - b t| ≤ ε) :
    (∫ s, |encode R a s - encode R b s| ∂normal) ≤ 2*R*ε := by
  rw [area ha hb ma mb]
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const ε)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => (cdf_lipschitz _ _).trans (he t ht)))
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  exact le_of_eq (by ring)

theorem squared_area_bound (hR : 0 ≤ R) (ha : Measurable a) (hb : Measurable b)
    (ma : MonotoneOn a (Icc (-R) R)) (mb : MonotoneOn b (Icc (-R) R))
    {ε : ℝ} (he : ∀ t ∈ Icc (-R) R, |a t - b t| ≤ ε) :
    (∫ s, (encode R a s - encode R b s)^2 ∂normal) ≤ (2*R)^2*ε := by
  have h (s : ℝ) : |encode R a s - encode R b s| ≤ 2*R := by
    obtain ⟨hl,hu⟩ := encode_mem hR a s
    obtain ⟨hl',hu'⟩ := encode_mem hR b s
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hi : Integrable (fun s => |encode R a s - encode R b s|) normal := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp ((encode_mono R a).measurable.sub
        (encode_mono R b).measurable)).aestronglyMeasurable) (2*R) ?_
    exact ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_abs]; exact h s
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul (2*R))
    (ae_of_all _ fun s => by
      change _ ≤ 2*R*|encode R a s - encode R b s|
      rw [←sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (h s) (abs_nonneg _)))
  rw [integral_const_mul,sq,mul_assoc (2*R) (2*R) ε]
  exact mul_le_mul_of_nonneg_left (area_bound hR ha hb ma mb he) (by positivity)

end Witsenhausen

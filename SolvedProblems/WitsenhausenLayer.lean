module
public import SolvedProblems.WitsenhausenTransfer

/-! Integration against the law of the finite encoder using its threshold.
The threshold can jump and may have arbitrary values off the window. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set MeasureTheory ProbabilityTheory Filter Topology
variable {R : ℝ} {a : ℝ → ℝ}

theorem bit_expectation (x : ℝ) : (∫ s, bit x s ∂normal) = 1 - cdf x := by
  have e : bit x = (Ioi x).indicator (fun _ => (1:ℝ)) := by
    ext s
    simp [bit,indicator]
  rw [e,integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one,←compl_Iic,measureReal_compl measurableSet_Iic,
    probReal_univ,cdf]

theorem weighted_bit_int (ha : Measurable a) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Icc (-R) R)) :
    Integrable (Function.uncurry (fun s t => w t * bit (a t) s))
      (normal.prod (volume.restrict (Icc (-R) R))) := by
  have hi := hw.comp_snd normal
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul
    (bit_meas (ha.comp measurable_snd) measurable_fst).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    simp only [Pi.mul_apply,Function.comp_apply,bit]; split <;> simp

theorem layer_point (hr : 0 ≤ R) (hm : MonotoneOn a (Icc (-R) R))
    {u w : ℝ → ℝ} (hd : ∀ x, HasDerivAt u (w x) x) (hc : Continuous w) (s : ℝ) :
    u (encode R a s) = u (-R) + ∫ t in Icc (-R) R, w t * bit (a t) s := by
  let y := encode R a s
  have hy : y ∈ Icc (-R) R := encode_mem hr a s
  have he : ∀ᵐ t ∂volume, t ≠ y := by
    rw [ae_iff]
    simp
  have eint : (∫ t in Icc (-R) R, w t * bit (a t) s) =
      ∫ t in Icc (-R) y, w t := by
    rw [← show Icc (-R) R ∩ Icc (-R) y = Icc (-R) y from
      inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl hy.2),←setIntegral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae he] with t ht hne
    by_cases h : a t < s
    · have ht' : t ∈ Icc (-R) y := ⟨ht.1,le_encode hm ht h⟩
      rw [indicator_of_mem ht']
      simp [bit,h]
    have ht' : t ∉ Icc (-R) y := fun ht' => hne (ht'.2.antisymm
      (encode_le hm ht (le_of_not_gt h)))
    rw [indicator_of_notMem ht']
    simp [bit,h]
  rw [eint,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hy.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    add_sub_cancel]

theorem layer_moment (hr : 0 ≤ R) (hm : MonotoneOn a (Icc (-R) R))
    {u w : ℝ → ℝ} (hd : ∀ x, HasDerivAt u (w x) x) (hc : Continuous w) :
    (∫ s, u (encode R a s) ∂normal) =
      u (-R) + ∫ t in Icc (-R) R, w t * (1-cdf (a t)) := by
  obtain ⟨c,hm',he,henc⟩ := window_extension hr hm
  have hi := weighted_bit_int hm'.measurable (hc.integrableOn_Icc (a := -R) (b := R))
  rw [←henc]
  simp_rw [layer_point hr (hm'.monotoneOn (Icc (-R) R)) hd hc]
  have hj : Integrable (fun s => ∫ t in Icc (-R) R, w t * bit (c t) s) normal := hi.integral_prod_left
  rw [integral_add (integrable_const _) hj,integral_integral_swap hi,
    integral_const,probReal_univ,one_smul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [integral_const_mul,bit_expectation,he ht]

end Witsenhausen

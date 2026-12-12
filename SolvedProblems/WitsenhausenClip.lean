module
public import SolvedProblems.WitsenhausenTails

/-! Clipping an optimizer at the paper's window. Exceptional inputs
can be covered by the countably many thresholds at rational actions. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter

variable {H r : ℝ → ℝ} {R : ℝ}

theorem Tilts.encode_inside (h : Tilts H r) (hR : 0 ≤ R) :
    ∀ᵐ s ∂normal, |r s| ≤ R → encode R (threshold r) s = r s := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have he : ∀ᵐ s ∂normal, s ∉ range (fun q : ℚ => threshold r q) := by
    rw [ae_iff]
    simp only [not_not]
    exact (countable_range (fun q : ℚ => threshold r q)).measure_zero normal
  have hm := (threshold_spec h.strict.monotone h.unbounded).1.monotoneOn (s := Icc (-R) R)
  filter_upwards [he] with s hs
  intro hr
  rw [abs_le] at hr
  have hc := encode_mem hR (threshold r) s
  rcases lt_trichotomy (encode R (threshold r) s) (r s) with hl|hl|hl
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
    have hlt : threshold r q < s := by
      apply lt_of_le_of_ne _ (fun e => hs ⟨q,e⟩)
      exact le_of_not_gt fun ht => hq'.not_ge ((h.cuts _).1 s ht).le
    exact (hq.not_ge (le_encode hm ⟨hc.1.trans hq.le,hq'.le.trans hr.2⟩ hlt)).elim
  · exact hl
  · obtain ⟨t,ht,ht'⟩ := exists_between hl
    have hu : s ≤ threshold r t := le_of_not_gt fun e => ht.not_ge ((h.cuts _).2 s e).le
    exact (ht'.not_ge (encode_le hm ⟨hr.1.trans ht.le,ht'.le.trans hc.2⟩ hu)).elim

variable {lam σ B : ℝ} {f g b : ℝ → ℝ}

theorem envelope_window {h s : ℝ} (hB : 2 ≤ B) (hh : 11 ≤ h) (hbh : B ≤ h)
    (hs : |s| ≤ 16*h) : envelope B (32*B^4) s ≤ 32*B^2*h := by
  have hb : 0 < B := by linarith
  have h₁ : Real.sqrt (2*B*(32*B^4)) ≤ 8*B^3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ B by linarith)
      (show 0 ≤ B^5 by positivity)]
  have h₂ : 2*(|s|+1)+8*B^2 ≤ 32*B*h := by
    nlinarith [mul_le_mul_of_nonneg_right hbh hb.le,
      mul_le_mul_of_nonneg_right hB (show 0 ≤ h by linarith)]
  unfold envelope
  linarith [mul_le_mul_of_nonneg_left h₂ hb.le]

theorem optimal_clip (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    {k : ℝ} (hk : 11 ≤ k) (hbk : B ≤ k) :
    Monotone b ∧ ∀ᵐ s ∂normal, |f s| ≤ 32*B^2*k*(1+|s|) ∧
      (|s| ≤ 16*k → |f s| ≤ 32*B^2*k ∧ encode (32*B^2*k) b s = f s) := by
  have hb := h.pos
  have hp : 0 < k := by linarith
  have hl := h.lam_pos
  have hs := h.sigma
  obtain ⟨r,he,hr⟩ := optimal_response hl hs hf opt hg
  have ha := hr.tilts hl hs (measurable_bayes hf) (noise_finite hl hs hf opt)
  have hs' := threshold_spec ha.strict.monotone ha.unbounded
  have eq : threshold r = b := by
    funext t
    apply normal_Iic_injective
    change normal (Iic _) = normal (Iic _)
    rw [←hu,←measure_congr (hs'.2.2 t)]
    apply measure_congr
    filter_upwards [he] with s he'
    simp [he']
  subst b
  have hgrowth := (threshold_growth h hf hg opt hu).2
  have hH := (normalized_smooth hl hs hf opt).1
  refine ⟨hs'.1,?_⟩
  filter_upwards [he,ha.encode_inside (show 0 ≤ 32*B^2*k by positivity)] with s he' hc
  rw [he']
  have bound : |r s| ≤ envelope B (32*B^4) s := by
    by_contra! high
    have ht : growth B (32*B^4) (r s) (threshold r (r s)) := by
      unfold growth
      linarith [hgrowth (r s),abs_nonneg (r s)]
    have bad := beyond hb ht high
    rw [(ha.at_action hH s).2] at bad
    exact lt_irrefl _ bad
  constructor
  · have hzero := envelope_window h.size hk hbk (s := 0) (by rw [abs_zero]; positivity)
    unfold envelope at hzero bound
    rw [abs_zero] at hzero
    have hle : 2*B ≤ 32*B^2*k := by linarith [Real.sqrt_nonneg (2*B*(32*B^4))]
    linarith [mul_le_mul_of_nonneg_right hle (abs_nonneg s)]
  · intro hsmall
    have ht := bound.trans (envelope_window h.size hk hbk hsmall)
    exact ⟨ht,hc ht⟩

end Witsenhausen

module
public import SolvedProblems.WitsenhausenRegular

/-! An inverse representation for every optimizer. This construction uses
cutoffs of the monotone response directly. It makes no assertion about
the number or analytic form of the pieces of the resulting threshold. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal

variable {f g : ℝ → ℝ} {lam σ : ℝ}

theorem Response.deviation (h : Response lam σ g f) (hl : 0 < lam)
    (hn : ∀ t, noiseLoss g t ≠ ⊤) (s t : ℝ) :
    (f s - σ*s)^2 ≤ (t - σ*s)^2 + (noiseLoss g t).toReal / lam := by
  have he := le_trans (le_self_add : ENNReal.ofReal (lam*(f s-σ*s)^2) ≤
    action lam σ g s (f s)) ((h s).2 t)
  rw [action, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hn t⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (hn t), ENNReal.toReal_ofReal (by positivity)] at he
  rw [←sub_le_iff_le_add',le_div_iff₀ hl]
  linarith

theorem Response.unbounded (h : Response lam σ g f) (hl : 0 < lam) (hs : 0 < σ)
    (hn : ∀ t, noiseLoss g t ≠ ⊤) (t : ℝ) :
    (∃ s, f s < t) ∧ (∃ s, t < f s) := by
  let d (x : ℝ) := (noiseLoss g x).toReal / lam
  have hd (x : ℝ) : 0 ≤ d x := by unfold d; positivity
  constructor
  · let s := (t-1-d (t-1))/σ
    have he : σ*s = t-1-d (t-1) := mul_div_cancel₀ _ hs.ne'
    have hu := h.deviation hl hn s (t-1)
    change _ ≤ _ + d (t-1) at hu
    rw [he] at hu
    refine ⟨s,?_⟩
    by_contra! ha
    nlinarith [hd (t-1),mul_nonneg (sub_nonneg.mpr ha) (hd (t-1)),sq_nonneg (f s-t)]
  · let s := (t+1+d (t+1))/σ
    have he : σ*s = t+1+d (t+1) := mul_div_cancel₀ _ hs.ne'
    have hu := h.deviation hl hn s (t+1)
    change _ ≤ _ + d (t+1) at hu
    rw [he] at hu
    refine ⟨s,?_⟩
    by_contra! ha
    nlinarith [hd (t+1),mul_nonneg (sub_nonneg.mpr ha) (hd (t+1)),sq_nonneg (f s-t)]

def threshold (f : ℝ → ℝ) (t : ℝ) := sSup {s | f s ≤ t}

theorem threshold_spec (hm : Monotone f)
    (hu : ∀ t, (∃ s, f s < t) ∧ (∃ s, t < f s)) :
    Monotone (threshold f) ∧ f =ᵐ[normal] inverse (threshold f) ∧
    ∀ t, {s | f s ≤ t} =ᵐ[normal] Iic (threshold f t) := by
  have hn (t : ℝ) : {s | f s ≤ t}.Nonempty := by
    obtain ⟨s,hs⟩ := (hu t).1
    exact ⟨s,hs.le⟩
  have hb (t : ℝ) : BddAbove {s | f s ≤ t} := by
    obtain ⟨s,hs⟩ := (hu t).2
    exact ⟨s,fun x hx => le_of_not_gt fun h => hs.not_ge ((hm h.le).trans hx)⟩
  have hlo {s t : ℝ} (h : f s ≤ t) : s ≤ threshold f t := le_csSup (hb t) h
  have hhi {s t : ℝ} (h : t < f s) : threshold f t ≤ s :=
    csSup_le (hn t) fun _ hx => le_of_not_gt fun hu => h.not_ge ((hm hu.le).trans hx)
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨fun x y h => csSup_le (hn x) fun _ hx => hlo (le_trans hx h),?_,?_⟩
  · have hc : ∀ᵐ x ∂normal, ContinuousAt f x :=
      ae_iff.mpr (hm.countable_not_continuousAt.measure_zero normal)
    filter_upwards [hc] with s hs
    have hl : ∀ t < f s, threshold f t ≤ s := fun _ h => hhi h
    have he : {t | threshold f t ≤ s}.Nonempty := ⟨f s - 1,hl _ (by linarith)⟩
    have ha : f s ∈ upperBounds {t | threshold f t ≤ s} := by
      intro t ht
      by_contra! h
      obtain ⟨l,u,hx,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs (gt_mem_nhds h))
      obtain ⟨y,hy,hy'⟩ := exists_between hx.2
      have hyt : f y < t := hI ⟨hx.1.trans hy,hy'⟩
      exact hy.not_ge ((hlo hyt.le).trans ht)
    exact le_antisymm (le_of_forall_lt_imp_le_of_dense fun _ ht =>
      le_csSup ⟨_,ha⟩ (hl _ ht)) (csSup_le he ha)
  · intro t
    have hx : ∀ᵐ s ∂normal, s ≠ threshold f t := by simp [ae_iff]
    filter_upwards [hx] with s hs
    exact propext (show f s ≤ t ↔ s ≤ threshold f t from
      ⟨hlo,fun h => le_of_not_gt fun h' => hs (le_antisymm h (hhi h'))⟩)

theorem bayes_congr {F : ℝ → ℝ} (h : f =ᵐ[normal] F) : bayes f = bayes F := by
  funext z
  unfold bayes first mass
  congr 1
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [hx]
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    simp [hx]

theorem optimal_representation (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f)
    (hg : Measurable g) (opt : cost lam σ f g = value lam σ) :
    ∃ b, Monotone b ∧ f =ᵐ[normal] inverse b ∧ g =ᵐ[volume] bayes (inverse b) ∧
      ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)) := by
  obtain ⟨F,hF,hr⟩ := optimal_response hl hs hf opt hg
  obtain ⟨hm,hi,hb⟩ := threshold_spec (hr.mono hl hs)
    (hr.unbounded hl hs (noise_finite hl hs hf opt))
  refine ⟨threshold F,hm,hF.trans hi,?_,?_⟩
  · rw [← bayes_congr (hF.trans hi)]
    exact decoder_unique hf hg opt
  · intro t
    apply measure_congr
    apply EventuallyEq.trans _ (hb t)
    filter_upwards [hF] with s he
    simp [he]

end Witsenhausen

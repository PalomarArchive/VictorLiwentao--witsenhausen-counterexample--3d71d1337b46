module
public import SolvedProblems.WitsenhausenSmooth

/-! The derivative of the action gives a left inverse. Strict increase
of the optimal representative pins down the threshold even at a tie. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter Topology

variable {lam σ : ℝ} {f g b : ℝ → ℝ}

def leftInverse (lam σ : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  (2*lam*t + ∫ z, slopeLoss g t z)/(2*lam*σ)

theorem Response.left_inverse (h : Response lam σ g f) (hl : 0 < lam) (hs : 0 < σ)
    (hg : Measurable g) (hn : ∀ t, noiseLoss g t ≠ ⊤) :
    Function.LeftInverse (leftInverse lam σ g) f := by
  intro s
  let G := fun t => lam*(t-σ*s)^2 + (noiseLoss g t).toReal
  have he (t : ℝ) : (action lam σ g s t).toReal = G t := by
    rw [action,ENNReal.toReal_add ENNReal.ofReal_ne_top (hn _),
      ENNReal.toReal_ofReal (by positivity)]
  have hm : IsMinOn G univ (f s) := by
    intro t _
    change G (f s) ≤ G t
    rw [←he,←he]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hn _⟩) ((h s).2 t)
  have hd : HasDerivAt G (lam*(2*(f s-σ*s)) + ∫ z, slopeLoss g (f s) z) (f s) := by
    simpa [G,Pi.pow_def,Pi.add_def] using
      (((((hasDerivAt_id' (f s)).sub_const (σ*s)).pow 2).const_mul lam).add (noise_deriv hg hn (f s)))
  have hz := (hm.isLocalMin univ_mem).hasDerivAt_eq_zero hd
  unfold leftInverse
  rw [div_eq_iff (by positivity)]
  linarith

theorem strict_optimal (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f) (hg : Measurable g)
    (ho : cost lam σ f g = value lam σ) :
    ∃ F, f =ᵐ[normal] F ∧ StrictMono F ∧
      Function.LeftInverse (leftInverse lam σ (bayes f)) F := by
  obtain ⟨F,he,hr⟩ := optimal_response hl hs hf ho hg
  have h := hr.left_inverse hl hs (measurable_bayes hf) (noise_finite hl hs hf ho)
  exact ⟨F,he,(hr.mono hl hs).strictMono_of_injective h.injective,h⟩

theorem dense_ae {p : ℝ → Prop} (hp : ∀ᵐ s ∂normal, p s) {a b : ℝ} (h : a < b) :
    ∃ s ∈ Ioo a b, p s := by
  have hu : ∀ᵐ s ∂volume, p s :=
    hp.filter_mono (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le
  exact Measure.exists_mem_of_measure_ne_zero_of_ae
    (by rw [Real.volume_Ioo,ENNReal.ofReal_ne_zero_iff]; exact sub_pos.mpr h)
    (ae_restrict_of_ae hu)

variable {B C : ℝ} (hB : 0 < B) (ht : ∀ t, growth B C t (b t))
    (hm : Monotone b) (hF : StrictMono f) (he : inverse b =ᵐ[normal] f)
include hB ht hm hF he

theorem inverse_cuts (x : ℝ) :
    (∀ s < b x, f s < x) ∧ (∀ s > b x, x < f s) := by
  constructor
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := dense_ae he hs
    apply lt_of_lt_of_le (hF hr.1)
    rw [←hr']
    exact csSup_le (lower_nonempty hB ht r) fun y hy =>
      le_of_not_gt fun h => hr.2.not_ge ((hm h.le).trans hy)
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := dense_ae he hs
    apply lt_of_le_of_lt _ (hF hr.2)
    rw [←hr']
    exact le_csSup (upper_bounded hB ht r) hr.1.le

theorem threshold_unique : b = threshold f := by
  funext t
  obtain ⟨hl,hu⟩ := inverse_cuts hB ht hm hF he t
  have hb : b t ∈ upperBounds {s | f s ≤ t} :=
    fun _ hx => le_of_not_gt fun h => (hu _ h).not_ge hx
  have hn : {s | f s ≤ t}.Nonempty := ⟨b t-1,(hl _ (by linarith)).le⟩
  exact le_antisymm (le_of_forall_lt_imp_le_of_dense fun x hx =>
    le_csSup ⟨_,hb⟩ (hl x hx).le) (csSup_le hn hb)

theorem threshold_continuous : Continuous b := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.mpr
  constructor
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := exists_between hs
    have hh := (inverse_cuts hB ht hm hF he x).1 r hr'
    filter_upwards [lt_mem_nhds hh] with y hy
    exact hr.trans_le (le_of_not_gt fun h => (not_lt.mpr (le_of_lt hy))
      ((inverse_cuts hB ht hm hF he y).2 r h))
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := exists_between hs
    have hh := (inverse_cuts hB ht hm hF he x).2 r hr
    filter_upwards [gt_mem_nhds hh] with y hy
    exact lt_of_le_of_lt (le_of_not_gt fun h => (not_lt.mpr (le_of_lt hy))
      ((inverse_cuts hB ht hm hF he y).1 r h)) hr'

end Witsenhausen

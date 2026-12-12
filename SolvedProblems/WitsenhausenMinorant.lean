module
public import SolvedProblems.WitsenhausenStrict
public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Convex.Continuous

/-! A one-dimensional convex minorant from a strictly increasing choice
of minimizers for all linear tilts. The choice may have jumps. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set Filter Topology

structure Tilts (H f : ℝ → ℝ) : Prop where
  strict : StrictMono f
  unbounded : ∀ t, (∃ s, f s < t) ∧ (∃ s, t < f s)
  supports : ∀ s t, H (f s) + s*(t - f s) ≤ H t

def line (H f : ℝ → ℝ) (s t : ℝ) := H (f s) + s*(t-f s)
def minorant (H f : ℝ → ℝ) (t : ℝ) := line H f (threshold f t) t

namespace Tilts
variable {H f : ℝ → ℝ} (h : Tilts H f)
include h

theorem cuts (t : ℝ) :
    (∀ s < threshold f t, f s < t) ∧ (∀ s > threshold f t, t < f s) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.unbounded t
  have hn : {s | f s ≤ t}.Nonempty := ⟨a,ha.le⟩
  have hu : BddAbove {s | f s ≤ t} :=
    ⟨b,fun _ hx => le_of_not_gt fun ht => hb.not_ge ((h.strict ht).le.trans hx)⟩
  constructor
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_lt_csSup hn hs
    exact (h.strict hr').trans_le hr
  · intro s hs
    exact lt_of_not_ge fun he => hs.not_ge (le_csSup hu he)

theorem continuous : Continuous (threshold f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_order.mpr
  constructor
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := exists_between hs
    filter_upwards [lt_mem_nhds ((h.cuts t).1 r hr')] with y hy
    exact hr.trans_le (le_of_not_gt fun h' => (not_lt.mpr (le_of_lt hy)) ((h.cuts y).2 r h'))
  · intro s hs
    obtain ⟨r,hr,hr'⟩ := exists_between hs
    filter_upwards [gt_mem_nhds ((h.cuts t).2 r hr)] with y hy
    exact lt_of_le_of_lt (le_of_not_gt fun h' => (not_lt.mpr (le_of_lt hy))
      ((h.cuts y).1 r h')) hr'

theorem line_le (s r t : ℝ) :
    line H f s t ≤ line H f r t + (s-r)*(t-f r) := by
  unfold line
  linarith [h.supports s (f r)]

theorem dominates (s t : ℝ) : line H f s t ≤ minorant H f t := by
  let b := threshold f t
  have hc : Continuous (fun r => line H f b t + (r-b)*(t-f b)) := by fun_prop
  have hh : line H f b t + (b-b)*(t-f b) = minorant H f t := by simp [minorant,b]
  rw [←hh]
  rcases lt_trichotomy s b with hs|rfl|hs
  · apply ge_of_tendsto ((hc.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b)))
    filter_upwards [Ioo_mem_nhdsLT hs] with r hr
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.1.le)
      (sub_nonneg.mpr ((h.cuts t).1 r hr.2).le)
    exact (h.line_le s r t).trans ((add_le_of_nonpos_right h₁).trans (h.line_le r b t))
  · simp
  · apply ge_of_tendsto ((hc.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b)))
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.2.le)
      (sub_nonpos.mpr ((h.cuts t).2 r hr.1).le)
    exact (h.line_le s r t).trans ((add_le_of_nonpos_right h₁).trans (h.line_le r b t))

theorem support (x y : ℝ) :
    minorant H f x + threshold f x*(y-x) ≤ minorant H f y := by
  have he := h.dominates (threshold f x) y
  unfold minorant line at *
  linarith

theorem below : minorant H f ≤ H := fun t => h.supports _ t

theorem contact (s : ℝ) : minorant H f (f s) = H (f s) := by
  apply le_antisymm (h.below _)
  simpa [line] using h.dominates s (f s)

theorem gap (x y : ℝ) (hxy : x ≤ y) (hg : ∀ t ∈ Ioo x y, minorant H f t < H t) :
    threshold f x = threshold f y := by
  have hm := (threshold_spec h.strict.monotone h.unbounded).1
  apply le_antisymm (hm hxy)
  by_contra! hn
  obtain ⟨s,hs,ht⟩ := exists_between hn
  exact (hg (f s) ⟨(h.cuts x).2 s hs,(h.cuts y).1 s ht⟩).ne (h.contact s)

theorem convex : ConvexOn ℝ univ (minorant H f) := by
  refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_univ,?_⟩
  intro x y z _ _ hxy hyz
  apply le_trans (b := threshold f y)
  · rw [div_le_iff₀ (sub_pos.mpr hxy)]
    linarith [h.support y x]
  · rw [le_div_iff₀ (sub_pos.mpr hyz)]
    linarith [h.support y z]

theorem greatest : IsGreatest {G | ConvexOn ℝ univ G ∧ G ≤ H} (minorant H f) := by
  refine ⟨⟨h.convex,h.below⟩,?_⟩
  rintro G ⟨hc,hle⟩ t
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  obtain ⟨s,c,hl,he⟩ := hc.exists_affine_le_of_lt_real (mem_univ t) ha isClosed_univ
    (hc.continuousOn isOpen_univ).lowerSemicontinuousOn
  apply le_trans _ (h.dominates s t)
  unfold line
  linarith [hl (f s) (mem_univ _), hle (f s)]

theorem derivative (t : ℝ) : HasDerivAt (minorant H f) (threshold f t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc := (h.continuous.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  have hb : ∀ᶠ y in 𝓝[≠] t, slope (minorant H f) t y ∈
      Icc (min (threshold f t) (threshold f y)) (max (threshold f t) (threshold f y)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show y ≠ t from hy) with hyt|hty
    · constructor
      · apply le_trans (min_le_right _ _)
        rw [le_div_iff_of_neg (sub_neg.mpr hyt)]
        linarith [h.support y t]
      · apply le_trans _ (le_max_left _ _)
        rw [div_le_iff_of_neg (sub_neg.mpr hyt)]
        linarith [h.support t y]
    · constructor
      · apply le_trans (min_le_left _ _)
        rw [le_div_iff₀ (sub_pos.mpr hty)]
        linarith [h.support t y]
      · apply le_trans _ (le_max_right _ _)
        rw [div_le_iff₀ (sub_pos.mpr hty)]
        linarith [h.support y t]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := threshold f t)).min hc)
    (by simpa using (tendsto_const_nhds (x := threshold f t)).max hc)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Tilts
end Witsenhausen

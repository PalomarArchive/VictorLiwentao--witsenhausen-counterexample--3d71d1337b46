module
public import SolvedProblems.WitsenhausenAction

/-! Diagonal compactness for monotone controls, with pointwise bounds
allowed to vary with the input. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Filter Topology MeasureTheory ProbabilityTheory Set

theorem monotone_subsequence (F : ℕ → ℝ → ℝ) (hm : ∀ n, Monotone (F n))
    (r : ℝ → ℝ) (hr : ∀ n x, |F n x| ≤ r x) :
    ∃ (f : ℝ → ℝ) (φ : ℕ → ℕ), Monotone f ∧ StrictMono φ ∧
      ∀ᵐ x ∂normal, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  let U (q : ℚ) := Icc (-r q) (r q)
  let v (n : ℕ) (q : ℚ) := F n q
  have hv : ∀ n, v n ∈ univ.pi U := fun n q _ => abs_le.mp (hr n q)
  obtain ⟨g,_,φ,hφ,hg⟩ := (isCompact_univ_pi (fun q => show IsCompact (U q) from
    isCompact_Icc)).tendsto_subseq hv
  let f (s : ℝ) := liminf (fun n => F (φ n) s) atTop
  have hfm : Monotone f := by
    intro x y hxy
    have hl : BddBelow (range (fun n => F (φ n) x)) :=
      ⟨-r x, by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (hr _ x)).1⟩
    have hu : BddAbove (range (fun n => F (φ n) y)) :=
      ⟨r y, by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (hr _ y)).2⟩
    exact liminf_le_liminf (.of_forall fun n => hm (φ n) hxy)
      hl.isBoundedUnder_of_range hu.isBoundedUnder_of_range.isCoboundedUnder_ge
  have hq (q : ℚ) : Tendsto (fun n => F (φ n) q) atTop (𝓝 (f q)) := by
    have h : Tendsto (fun n => F (φ n) q) atTop (𝓝 (g q)) := tendsto_pi_nhds.mp hg q
    rw [show f q = g q from h.liminf_eq]
    exact h
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have hc : ∀ᵐ x ∂normal, ContinuousAt f x :=
    ae_iff.mpr (hfm.countable_not_continuousAt.measure_zero normal)
  refine ⟨f,φ,hfm,hφ,?_⟩
  filter_upwards [hc] with x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨l,u,hx',hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hx (lt_mem_nhds ha))
    obtain ⟨q,hl,hq'⟩ := exists_rat_btwn hx'.1
    have h : a < f q := hU ⟨hl,hq'.trans hx'.2⟩
    filter_upwards [(hq q).eventually (lt_mem_nhds h)] with n hn
    exact lt_of_lt_of_le hn (hm _ hq'.le)
  · intro a ha
    obtain ⟨l,u,hx',hU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hx (gt_mem_nhds ha))
    obtain ⟨q,hq',hu⟩ := exists_rat_btwn hx'.2
    have h : f q < a := hU ⟨hx'.1.trans hq',hu⟩
    filter_upwards [(hq q).eventually (gt_mem_nhds h)] with n hn
    exact lt_of_le_of_lt (hm _ hq'.le) hn

end Witsenhausen

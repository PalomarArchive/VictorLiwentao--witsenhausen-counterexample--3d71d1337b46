module
public import SolvedProblems.WitsenhausenThreshold

/-! Inverting limits without a lower derivative bound. Removing all
threshold values at rationals handles every plateau simultaneously. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter Topology

variable {B C : ℝ} {b : ℝ → ℝ} (hB : 0 < B) (hg : ∀ t, growth B C t (b t))
include hB hg

theorem lower_nonempty (s : ℝ) : {t | b t ≤ s}.Nonempty := by
  have hp := envelope_pos hB C s
  let t := -envelope B C s - 1
  have ht : envelope B C s < |t| := by unfold t; linarith [neg_le_abs (-envelope B C s - 1)]
  have he := beyond hB (hg t) ht
  refine ⟨t,show b t ≤ s from ?_⟩
  by_contra! h
  exact he.not_ge (mul_le_mul_of_nonpos_left h.le (by unfold t; linarith))

theorem upper_bounded (s : ℝ) : BddAbove {t | b t ≤ s} := by
  refine ⟨envelope B C s, fun t ht => ?_⟩
  by_contra! h
  have he := beyond hB (hg t) (h.trans_le (le_abs_self t))
  exact he.not_ge (mul_le_mul_of_nonneg_left ht ((envelope_pos hB C s).trans h).le)

theorem inverse_mono : Monotone (inverse b) := fun s u h =>
  csSup_le (lower_nonempty hB hg s) fun _ ht =>
    le_csSup (upper_bounded hB hg u) (le_trans ht h)

variable {R : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    (hR : Tendsto R atTop atTop)
    (ha : ∀ n, MonotoneOn (a n) (Icc (-(R n)) (R n)))
    (hlim : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (b t)))
omit hB hg in
include hR in
theorem eventually_mem_window (t : ℝ) : ∀ᶠ n in atTop, t ∈ Icc (-R n) (R n) := by
  filter_upwards [hR.eventually (eventually_ge_atTop |t|)] with n hn
  exact abs_le.mp hn

include hR ha hlim
omit hB hg in
theorem monotone_limit : Monotone b := by
  intro x y h
  apply le_of_tendsto_of_tendsto (hlim x) (hlim y)
  filter_upwards [eventually_mem_window hR x,eventually_mem_window hR y] with n hx hy
  exact ha n hx hy h

theorem encode_ae :
    ∀ᵐ s ∂normal, Tendsto (fun n => encode (R n) (a n) s) atTop (𝓝 (inverse b s)) := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have he : ∀ᵐ s ∂normal, s ∉ range (fun q : ℚ => b q) := by
    rw [ae_iff]
    simp only [not_not]
    exact (countable_range (fun q : ℚ => b q)).measure_zero normal
  filter_upwards [he] with s hs
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨x,hx,hlx⟩ := exists_lt_of_lt_csSup (lower_nonempty hB hg s) hl
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlx
    have hu : b q < s := lt_of_le_of_ne
      ((monotone_limit hR ha hlim hq'.le).trans hx) (fun h => hs ⟨q,h⟩)
    filter_upwards [eventually_mem_window hR q, (hlim q).eventually (gt_mem_nhds hu)] with n hn hn'
    exact hq.trans_le (le_encode (ha n) hn hn')
  · intro u hu
    obtain ⟨t,ht,ht'⟩ := exists_between hu
    have hl : s < b t := lt_of_not_ge fun h => ht.not_ge (le_csSup (upper_bounded hB hg s) h)
    filter_upwards [eventually_mem_window hR t, (hlim t).eventually (lt_mem_nhds hl)] with n hn hn'
    exact lt_of_le_of_lt (encode_le (ha n) hn (le_of_lt hn')) ht'

omit hB hg hR ha hlim in
theorem envelope_l2 (B C : ℝ) : MemLp (envelope B C) 2 normal := by
  have h : MemLp id 2 normal := memLp_id_gaussianReal' 2 (by norm_num)
  unfold envelope
  simpa only [Pi.add_def,id_eq,Real.norm_eq_abs] using
    (((h.norm.add (memLp_const 1)).const_mul (2*B)).add (memLp_const (Real.sqrt (2*B*C))))

theorem encode_l2 (hr : ∀ n, 0 ≤ R n)
    (ht : ∀ n, ∀ t ∈ Icc (-R n) (R n), growth B C t (a n t)) :
    Tendsto (fun n => ∫ s, (encode (R n) (a n) s - inverse b s)^2 ∂normal) atTop (𝓝 0) := by
  have hc := encode_ae hB hg hR ha hlim
  have hi := (inverse_mono hB hg).measurable
  have hb n s := encode_bound hB (hr n) (ha n) (ht n) s
  have hd : Integrable (fun s => (2*envelope B C s)^2) normal :=
    ((envelope_l2 B C).const_mul 2).integrable_sq
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂normal := by simp
  rw [h0]
  apply tendsto_integral_of_dominated_convergence _ _ hd
  · intro n
    filter_upwards [hc] with s hs
    have he : |inverse b s| ≤ envelope B C s := le_of_tendsto hs.abs (.of_forall fun k => hb k s)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_sub (encode (R n) (a n) s) (inverse b s), hb n s]) 2
  · filter_upwards [hc] with s hs
    simpa using (hs.sub (tendsto_const_nhds (x := inverse b s))).pow 2
  · intro n
    have := (encode_mono (R n) (a n)).measurable
    fun_prop

end Witsenhausen

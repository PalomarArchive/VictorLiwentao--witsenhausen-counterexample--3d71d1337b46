module
public import SolvedProblems.WitsenhausenScores

/-! The implication in Section 5 from finite-list estimates to actual
Gaussian optimality. The last selected word is allowed to change its
predecessors with the requested depth. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Filter Topology MeasureTheory Set

/-- Section 3 supplies such an approximation for each optimal threshold.
The middle L² estimate of that section is unnecessary in Section 5. -/
def Covered (lam σ : ℝ) (B : ℕ) (L : Lists) (A : ℕ → ℕ → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ n, ∃ i ∈ L.words n, risk lam σ B n (A n i) ≤ (value lam σ).toReal + tau B n^26 ∧
    ∀ t ∈ Icc (-radius B n) (radius B n), dist (A n i t) (b t) ≤ tau B n^60

def Converges (lam σ : ℝ) (B : ℕ) (a : ℕ → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  let F := fun n => encode (radius B n) (a n)
  TendstoLocallyUniformly a b atTop ∧
  Monotone b ∧ Measurable (inverse b) ∧ Measurable (bayes (inverse b)) ∧
  (∀ᵐ s ∂normal, Tendsto (fun n => F n s) atTop (𝓝 (inverse b s))) ∧
  Tendsto (fun n => ∫ s, (F n s - inverse b s)^2 ∂normal) atTop (𝓝 0) ∧
  TendstoLocallyUniformly (fun n => bayes (F n)) (bayes (inverse b)) atTop ∧
  cost lam σ (inverse b) (bayes (inverse b)) = value lam σ

theorem delta_half (B n : ℕ) : 2*tau B (n+1)^48 ≤ tau B n^48 := by
  have h := pow_le_pow_left₀ (tau_pos B (n+1)).le (tau_half B n) 48
  rw [mul_pow] at h
  have he := mul_le_mul_of_nonneg_left (show (1/2:ℝ)^48 ≤ 1/2 by norm_num)
    (show 0 ≤ tau B n^48 by positivity)
  linarith

theorem tau_pow_zero (B k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun n => tau B n ^ k) atTop (𝓝 0) := by
  simpa only [zero_pow hk] using (tau_zero B).pow k

namespace Accurate
variable {lam σ : ℝ} {B : ℕ} {C : ℝ} {L : Lists} {A : ℕ → ℕ → ℝ → ℝ}
    (h : Accurate lam σ B C L A)
include h

theorem edge_sound (n i j : ℕ) (he : (L.tree B).edge n i j) :
    ∀ t ∈ Icc (-radius B n) (radius B n), dist (A n i t) (A (n+1) j t) ≤ tau B n ^ 48 := by
  simp only [Lists.tree,Bool.and_eq_true,decide_eq_true_eq] at he
  exact (h.edge n i j he.1.1 he.1.2).mp he.2

theorem path_of_cover {b : ℝ → ℝ} (hc : Covered lam σ B L A b) :
    ∃ x, (L.tree B).Infinite x ∧ TendstoLocallyUniformly (fun n => A n (x n)) b atTop := by
  choose x hx hc' hd using hc
  have hr := radius_top h.pos
  refine ⟨x,⟨fun n => h.retained (hx n) (hc' n),?_⟩,?_⟩
  · intro n
    simp only [Lists.tree,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hx n,hx (n+1)⟩,(h.edge _ _ _ (hx n) (hx (n+1))).mpr ?_⟩
    intro t ht
    have hm := radius_mono B (Nat.le_succ n)
    have ht' : t ∈ Icc (-radius B (n+1)) (radius B (n+1)) :=
      ⟨(neg_le_neg hm).trans ht.1,ht.2.trans hm⟩
    have hs : tau B (n+1) ≤ tau B n := by linarith [tau_half B n,tau_pos B n]
    apply le_trans (dist_triangle_right _ _ (b t))
    linarith [hd n t ht,hd (n+1) t ht',pow_le_pow_left₀ (tau_pos _ _).le hs 60,(scale B n).2]
  · apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε he t
    obtain ⟨j,hj⟩ := (hr.eventually (eventually_gt_atTop |t|)).exists
    refine ⟨Icc (-radius B j) (radius B j), Icc_mem_nhds (abs_lt.mp hj).1 (abs_lt.mp hj).2, ?_⟩
    filter_upwards [eventually_ge_atTop j,
      (tau_pow_zero B 60 (by decide)).eventually (gt_mem_nhds he)] with n hn hn'
    intro y hy
    rw [dist_comm]
    have hm := radius_mono B hn
    exact (hd n y ⟨(neg_le_neg hm).trans hy.1,hy.2.trans hm⟩).trans_lt hn'

theorem alive {b : ℝ → ℝ} (hc : Covered lam σ B L A b) :
    ∀ n, ((L.tree B).paths n).Nonempty := by
  obtain ⟨_,hx,_⟩ := h.path_of_cover hc
  exact fun n => ⟨_,(L.tree B).path_of_infinite hx n⟩

theorem costs {x : ℕ → ℕ} (hx : ∀ n, x n ∈ (L.tree B).nodes n) :
    Tendsto (fun n => reduced lam σ (encode (radius B n) (A n (x n)))) atTop
      (𝓝 (value lam σ)) := by
  have hu : Tendsto (fun n => (value lam σ).toReal + 2*tau B n^12) atTop
      (𝓝 (value lam σ).toReal) := by
    simpa using (tendsto_const_nhds (x := (value lam σ).toReal)).add
      ((tau_pow_zero B 12 (by decide)).const_mul 2)
  have ht : Tendsto (fun n => risk lam σ B n (A n (x n))) atTop (𝓝 (value lam σ).toReal) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => risk_ge _ _ _ _ _) (fun n => h.near (hx n))
  have hn (n : ℕ) := encoder_finite lam σ (radius B n) (by unfold radius; positivity) (A n (x n))
  simpa only [risk,ENNReal.ofReal_toReal (value_finite _ _),ENNReal.ofReal_toReal (hn _)]
    using ENNReal.tendsto_ofReal ht

theorem optimal {x : ℕ → ℕ} (hx : ∀ n, x n ∈ (L.tree B).nodes n)
    {b : ℝ → ℝ} (hb : TendstoLocallyUniformly (fun n => A n (x n)) b atTop) :
    Converges lam σ B (fun n => A n (x n)) b := by
  have hw n := (Finset.mem_filter.mp (hx n)).1
  have ht n := h.test n _ (hw n)
  have hm n := h.mono n _ (hw n)
  have hr := radius_top h.pos
  have hp : 0 < (B:ℝ) := by exact_mod_cast h.pos
  have hl (t : ℝ) : Tendsto (fun n => A n (x n) t) atTop (𝓝 (b t)) :=
    hb.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  have hg (t : ℝ) : growth B C t (b t) := by
    apply ge_of_tendsto ((hl t).const_mul t)
    filter_upwards [eventually_mem_window hr t] with n hn
    exact ht n t hn
  have hc := encode_ae hp hg hr hm hl
  have hi := (inverse_mono hp hg).measurable
  have hf n := (encode_mono (radius B n) (A n (x n))).measurable
  exact ⟨hb,monotone_limit hr hm hl,hi,measurable_bayes hi,hc,
    encode_l2 hp hg hr hm hl (fun n => by unfold radius; positivity) ht,
    decoder_convergence hi hf hc,optimal_limit hi hf hc lam σ (h.costs hx)⟩

theorem selected {b : ℝ → ℝ} (hc : Covered lam σ B L A b) :
    ∃ bstar, Converges lam σ B
      (fun n => A n (Tree.entry ((L.tree B).first (h.alive hc) n) n)) bstar := by
  obtain ⟨u,hu⟩ := Tree.first_converges (radius_mono B) (delta_half B) h.edge_sound
    (radius_top h.pos) (fun n => by positivity) (tau_pow_zero B 48 (by decide)) (h.alive hc)
  exact ⟨u,h.optimal (fun n => Tree.terminal ((L.tree B).first_mem (h.alive hc) n)) hu⟩

theorem infinite {x : ℕ → ℕ} (hx : (L.tree B).Infinite x) :
    ∃ b, Converges lam σ B (fun n => A n (x n)) b := by
  obtain ⟨u,hu⟩ := Tree.infinite_converges (radius_mono B) (delta_half B) h.edge_sound
    (radius_top h.pos) (fun n => by positivity) (tau_pow_zero B 48 (by decide)) hx
  exact ⟨u,h.optimal hx.1 hu⟩

theorem converse {b : ℝ → ℝ} (hc : Covered lam σ B L A b) :
    ∃ x, (L.tree B).Infinite x ∧ Converges lam σ B (fun n => A n (x n)) b := by
  obtain ⟨x,hx,hl⟩ := h.path_of_cover hc
  exact ⟨x,hx,h.optimal hx.1 hl⟩

end Accurate
end Witsenhausen

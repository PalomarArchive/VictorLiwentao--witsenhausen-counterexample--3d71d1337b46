module
public import SolvedProblems.WitsenhausenSurvivors
public import SolvedProblems.WitsenhausenStrict

/-! The finite stopping criterion. Soundness does not use uniqueness.
Eventual success uses uniqueness only up to null sets of the encoder. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Filter Topology Set

def UniqueEncoder (lam σ : ℝ) : Prop :=
  ∀ f g, Measurable f → Measurable g → reduced lam σ f = value lam σ →
    reduced lam σ g = value lam σ → f =ᵐ[normal] g

def Diameter (L : Lists) (A : ℕ → ℕ → ℝ → ℝ) (B j m : ℕ) (d : ℝ) : Prop :=
  ∀ i ∈ (L.tree B).survivors j m, ∀ k ∈ (L.tree B).survivors j m,
    ∀ t ∈ Icc (-radius B j) (radius B j), dist (A j i t) (A j k t) ≤ d

namespace Accurate
variable {lam σ : ℝ} {B : ℕ} {C : ℝ} {L : Lists} {A : ℕ → ℕ → ℝ → ℝ}
    (h : Accurate lam σ B C L A)
include h

theorem path_growth {x : ℕ → ℕ} (hx : (L.tree B).Infinite x)
    {b : ℝ → ℝ} (hb : TendstoLocallyUniformly (fun n => A n (x n)) b atTop) :
    ∀ t, growth B C t (b t) := by
  intro t
  have hl : Tendsto (fun n => A n (x n) t) atTop (𝓝 (b t)) :=
    hb.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  apply ge_of_tendsto (hl.const_mul t)
  filter_upwards [eventually_mem_window (radius_top h.pos) t] with n hn
  exact h.test n _ (Finset.mem_filter.mp (hx.1 n)).1 t hn

theorem continuous_limit (hl : 0 < lam) (hs : 0 < σ) {x : ℕ → ℕ} (hx : (L.tree B).Infinite x)
    {b : ℝ → ℝ} (hb : Converges lam σ B (fun n => A n (x n)) b) : Continuous b := by
  obtain ⟨hu,hm,hf,hg,_,_,_,ho⟩ := hb
  obtain ⟨_,he,hF,_⟩ := strict_optimal hl hs hf hg ho
  exact threshold_continuous (by exact_mod_cast h.pos) (h.path_growth hx hu) hm hF he

theorem path_bound {x : ℕ → ℕ} (hx : (L.tree B).Infinite x)
    {b : ℝ → ℝ} (hb : TendstoLocallyUniformly (fun n => A n (x n)) b atTop)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc (-radius B j) (radius B j)) :
    dist (A j (x j) t) (b t) ≤ 2*tau B j^48 := by
  have hl : Tendsto (fun n => A n (x n) t) atTop (𝓝 (b t)) :=
    hb.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  apply le_of_tendsto (tendsto_const_nhds.dist hl)
  filter_upwards [eventually_ge_atTop j] with n hn
  have he := Tree.continuation (radius_mono B) (delta_half B) h.edge_sound
    ((L.tree B).path_of_infinite hx n) hn ht
  simp only [Tree.entry,List.getElem?_map,List.getElem?_range (Nat.lt_succ_of_le hn),
    List.getElem?_range (Nat.lt_succ_self n),Option.map_some,Option.getD_some] at he
  exact he.trans (sub_le_self _ (by positivity))

theorem test_sound {j m : ℕ} (hj : j ≤ m) {d : ℝ} (hd : Diameter L A B j m d)
    {i : ℕ} (hi : i ∈ (L.tree B).survivors j m)
    {b : ℝ → ℝ} (hc : Covered lam σ B L A b)
    {t : ℝ} (ht : t ∈ Icc (-radius B j) (radius B j)) :
    dist (A j i t) (b t) ≤ d + 2*tau B j^48 := by
  obtain ⟨x,hx,hb⟩ := h.path_of_cover hc
  exact (dist_triangle _ (A j (x j) t) _).trans (add_le_add
    (hd _ hi _ ((L.tree B).infinite_survives hx hj) t ht) (h.path_bound hx hb j ht))

theorem eventual_diameter (hl : 0 < lam) (hs : 0 < σ)
    (unique : UniqueEncoder lam σ) (j : ℕ) :
    ∀ᶠ m in atTop, Diameter L A B j m (4*tau B j^48) := by
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal hl hs
  obtain ⟨F,he,hF,_⟩ := strict_optimal hl hs hf.measurable hg ho
  have hm (x : ℕ → ℕ) (hx : (L.tree B).Infinite x) :
      TendstoLocallyUniformly (fun n => A n (x n)) (threshold F) atTop := by
    obtain ⟨b,hu,hb,hf',_,_,_,_,ho'⟩ := h.infinite hx
    have hi := (unique _ _ hf' hf.measurable ho' ho).trans he
    rw [← threshold_unique (by exact_mod_cast h.pos) (h.path_growth hx hu) hb hF hi]
    exact hu
  filter_upwards [(L.tree B).survivors_eventually j] with m hm'
  intro i hi k hk t ht
  obtain ⟨x,hx,rfl⟩ := hm' i hi
  obtain ⟨y,hy,rfl⟩ := hm' k hk
  apply le_trans (dist_triangle_right _ _ (threshold F t))
  linarith [h.path_bound hx (hm x hx) j ht,h.path_bound hy (hm y hy) j ht]

/-- For an arbitrary compact window and error, a level and finite
depth eventually pass the pairwise distance test. -/
theorem termination (hl : 0 < lam) (hs : 0 < σ) (unique : UniqueEncoder lam σ)
    (K ε : ℝ) (hε : 0 < ε) :
    ∃ j, K ≤ radius B j ∧ 4*tau B j^48 + 2*tau B j^48 < ε ∧
      ∀ᶠ m in atTop, j ≤ m ∧ Diameter L A B j m (4*tau B j^48) := by
  obtain ⟨j,hj,he⟩ := (((radius_top h.pos).eventually (eventually_ge_atTop K)).and
    ((tau_pow_zero B 48 (by decide)).eventually (gt_mem_nhds
      (show 0 < ε/6 by positivity)))).exists
  exact ⟨j,hj,by linarith,(eventually_ge_atTop j).and (h.eventual_diameter hl hs unique j)⟩

end Accurate
end Witsenhausen

module
public import SolvedProblems.WitsenhausenTree
public import SolvedProblems.WitsenhausenInverse

/-! Last vertices of the finite searches converge even with tied minima.
The convergence proof never assumes a computable stabilization depth. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Tree
open Filter Set Topology

variable {T : Tree} {A : ℕ → ℕ → ℝ → ℝ} {R δ : ℕ → ℝ}
    (hr : Monotone R) (hd : ∀ n, 2*δ (n+1) ≤ δ n)
    (edge_ok : ∀ n i k, T.edge n i k → ∀ t ∈ Icc (-R n) (R n),
      dist (A n i t) (A (n+1) k t) ≤ δ n)
include hr hd edge_ok

theorem continuation {n j : ℕ} {p : List ℕ} (hp : p ∈ T.paths n) (hj : j ≤ n)
    {t : ℝ} (ht : t ∈ Icc (-R j) (R j)) :
    dist (A j (entry p j) t) (A n (entry p n) t) ≤ 2*δ j - 2*δ n := by
  suffices ∀ m, j ≤ m → m ≤ n →
      dist (A j (entry p j) t) (A m (entry p m) t) ≤ 2*δ j - 2*δ m from this n hj le_rfl
  intro m hm
  induction hm with
  | refl => simp
  | @step m h ih =>
    intro hmn
    have hw : t ∈ Icc (-R m) (R m) := ⟨(neg_le_neg (hr h)).trans ht.1,ht.2.trans (hr h)⟩
    apply le_trans (dist_triangle _ (A m (entry p m) t) _)
    linarith [ih (Nat.le_of_succ_le hmn),hd m,edge_ok m _ _ (step hp hmn) t hw]

variable (hR : Tendsto R atTop atTop) (hn : ∀ n, 0 ≤ δ n)
    (hz : Tendsto δ atTop (𝓝 0))
    {p : ℕ → List ℕ} (hp : ∀ n, p n ∈ T.paths n)
    (stable : ∀ j, ∃ i, ∀ᶠ n in atTop, entry (p n) j = i)
include hR hn hz hp stable

theorem local_cauchy (ε : ℝ) (he : 0 < ε) (x : ℝ) :
    ∃ U ∈ 𝓝 x, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ U,
      dist (A m (entry (p m) m) t) (A n (entry (p n) n) t) ≤ ε := by
  obtain ⟨j,hj,hj'⟩ := ((hR.eventually (eventually_gt_atTop |x|)).and
    (hz.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  obtain ⟨i,hi⟩ := stable j
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hi.and (eventually_ge_atTop j))
  refine ⟨Icc (-R j) (R j), Icc_mem_nhds (abs_lt.mp hj).1 (abs_lt.mp hj).2,N,?_⟩
  intro m hm n hnm t ht
  have hh (k : ℕ) (hk : N ≤ k) :
      dist (A j i t) (A k (entry (p k) k) t) ≤ 2*δ j := by
    have h := continuation hr hd edge_ok (hp k) (hN k hk).2 ht
    rw [(hN k hk).1] at h
    linarith [hn k]
  apply le_trans (dist_triangle_left _ _ (A j i t))
  linarith [hh m hm,hh n hnm]

theorem last_converges :
    ∃ b, TendstoLocallyUniformly (fun n => A n (entry (p n) n)) b atTop := by
  have hc := local_cauchy hr hd edge_ok hR hn hz hp stable
  have h (x : ℝ) : CauchySeq (fun n => A n (entry (p n) n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨U,hU,N,hN⟩ := hc (ε/2) (by positivity) x
    exact ⟨N,fun m hm n hn' => (hN m hm n hn' x (mem_of_mem_nhds hU)).trans_lt (by linarith)⟩
  choose b hb using fun x => cauchySeq_tendsto_of_complete (h x)
  refine ⟨b,Metric.tendstoLocallyUniformly_iff.mpr ?_⟩
  intro ε he x
  obtain ⟨U,hU,N,hN⟩ := hc (ε/2) (by positivity) x
  refine ⟨U,hU,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn'
  intro t ht
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto ((hb t).dist tendsto_const_nhds)
    ((eventually_ge_atTop N).mono fun m hm => hN m hm n hn' t ht)

omit hp stable in
theorem first_converges (alive : ∀ n, (T.paths n).Nonempty) :
    ∃ b, TendstoLocallyUniformly (fun n => A n (entry (T.first alive n) n)) b atTop :=
  last_converges hr hd edge_ok hR hn hz (T.first_mem alive) (T.stabilizes alive)

omit hp stable in
theorem infinite_converges {x : ℕ → ℕ} (h : T.Infinite x) :
    ∃ b, TendstoLocallyUniformly (fun n => A n (x n)) b atTop := by
  let p (n : ℕ) := (List.range (n+1)).map x
  have he (j n : ℕ) (hjn : j ≤ n) : entry (p n) j = x j := by
    simp [entry,p,List.getElem?_range (Nat.lt_succ_of_le hjn)]
  have hs : ∀ j, ∃ i, ∀ᶠ n in atTop, entry (p n) j = i := fun j =>
    ⟨x j,(eventually_ge_atTop j).mono (he j)⟩
  simpa only [show ∀ n, entry ((List.range (n+1)).map x) n = x n from fun n => he n n le_rfl] using
    last_converges hr hd edge_ok hR hn hz (T.path_of_infinite h) hs
end Witsenhausen.Tree

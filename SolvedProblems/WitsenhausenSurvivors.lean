module
public import SolvedProblems.WitsenhausenPaths

/-! The finite branching argument behind the stopping test of §5.3.
At fixed level, every sufficiently long surviving vertex extends forever. -/
@[expose] public section
namespace Witsenhausen.Tree
open Filter Topology Set
variable (T : Tree)

def survivors (j n : ℕ) := (T.paths n).image fun p => entry p j

theorem entry_mem {j n : ℕ} {p : List ℕ} (hp : p ∈ T.paths n) (hj : j ≤ n) :
    entry p j ∈ T.nodes j := by
  simpa [entry] using terminal (restrict_path hp hj)

theorem infinite_survives {x : ℕ → ℕ} (h : T.Infinite x) {j n : ℕ} (hj : j ≤ n) :
    x j ∈ T.survivors j n := by
  exact Finset.mem_image.mpr ⟨_,T.path_of_infinite h n,
    by simp [entry,List.getElem?_range (Nat.lt_succ_of_le hj)]⟩

theorem extension {j i : ℕ} (h : ∃ᶠ n in atTop, i ∈ T.survivors j n) :
    ∃ x, T.Infinite x ∧ x j = i := by
  have hp (m : ℕ) : ∃ n ≥ m, ∃ p ∈ T.paths n, entry p j = i := by
    obtain ⟨n,hn,hi⟩ := frequently_atTop.mp h m
    exact ⟨n,hn,Finset.mem_image.mp hi⟩
  choose n hn p hpath he using hp
  let x (m k : ℕ) := if k ≤ n m then entry (p m) k else 0
  let V (k : ℕ) := insert 0 (T.nodes k : Set ℕ)
  have hv (m : ℕ) : x m ∈ univ.pi V := by
    intro k _
    unfold x
    split
    · exact .inr (T.entry_mem (hpath m) (by assumption))
    · exact .inl rfl
  have hc (k : ℕ) : IsCompact (V k) := ((T.nodes k).finite_toSet.insert 0).isCompact
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_univ_pi hc).tendsto_subseq hv
  have stable (k : ℕ) : ∀ᶠ m in atTop, entry (p (φ m)) k = y k ∧ k ≤ n (φ m) := by
    have hd : ∀ᶠ m in atTop, x (φ m) k = y k :=
      (tendsto_pi_nhds.mp hy k).eventually (p := fun u => u = y k) (by simp [nhds_discrete])
    filter_upwards [hd,eventually_ge_atTop k] with m hmk hm
    have hle : k ≤ n (φ m) := hm.trans ((hφ.id_le m).trans (hn _))
    exact ⟨by simpa [x,hle] using hmk,hle⟩
  refine ⟨y,⟨fun k => ?_,fun k => ?_⟩,?_⟩
  · obtain ⟨m,hm,hle⟩ := (stable k).exists
    rw [←hm]
    exact T.entry_mem (hpath _) hle
  · obtain ⟨m,⟨hm,_⟩,hm',hle⟩ := ((stable k).and (stable (k+1))).exists
    rw [←hm,←hm']
    exact step (hpath _) hle
  · obtain ⟨m,hm,_⟩ := (stable j).exists
    exact hm.symm.trans (he _)

theorem survivors_eventually (j : ℕ) :
    ∀ᶠ n in atTop, ∀ i ∈ T.survivors j n, ∃ x, T.Infinite x ∧ x j = i := by
  have h : ∀ᶠ n in atTop, ∀ i ∈ T.nodes j,
      i ∈ T.survivors j n → ∃ x, T.Infinite x ∧ x j = i := by
    apply (T.nodes j).eventually_all.mpr
    intro i _
    by_cases hi : ∃ᶠ n in atTop, i ∈ T.survivors j n
    · exact .of_forall fun _ _ => T.extension hi
    · filter_upwards [not_frequently.mp hi] with n hn
      exact fun he => (hn he).elim
  filter_upwards [h,eventually_ge_atTop j] with n hn hle
  intro i hi
  apply hn i _ hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  exact T.entry_mem hp hle

end Witsenhausen.Tree

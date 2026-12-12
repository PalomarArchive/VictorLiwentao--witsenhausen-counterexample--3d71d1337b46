module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Section 5. Number each list in description order. Level index 0
denotes level 1 of the manuscript. The path algorithm uses only the
finite lists and edge decisions up through the requested level. -/
@[expose] public section
namespace Witsenhausen
open Filter
structure Tree where
  nodes : ℕ → Finset ℕ
  edge : ℕ → ℕ → ℕ → Bool

namespace Tree
variable (T : Tree)
def entry (p : List ℕ) (j : ℕ) := p[j]?.getD 0

def paths : ℕ → Finset (List ℕ)
  | 0 => (T.nodes 0).image fun i => [i]
  | n+1 => (paths n).biUnion fun p =>
    ((T.nodes (n+1)).filter fun i => T.edge n (entry p n) i).image fun i => p ++ [i]

def Infinite (x : ℕ → ℕ) : Prop :=
  (∀ j, x j ∈ T.nodes j) ∧ ∀ j, T.edge j (x j) (x (j+1))

theorem path_of_infinite {x : ℕ → ℕ} (h : T.Infinite x) (n : ℕ) :
    (List.range (n+1)).map x ∈ T.paths n := by
  induction n with
  | zero => exact Finset.mem_image.mpr ⟨x 0,h.1 _,rfl⟩
  | succ n ih =>
    rw [paths,List.range_succ,List.map_append]
    refine Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_image.mpr ⟨x (n+1),
      Finset.mem_filter.mpr ⟨h.1 _,?_⟩,rfl⟩⟩
    simpa [entry,List.getElem?_range (Nat.lt_succ_self n)] using h.2 n

variable {T} {p : List ℕ} {n j : ℕ}
theorem decompose (hp : p ∈ T.paths (n+1)) :
    ∃ q ∈ T.paths n, ∃ i ∈ T.nodes (n+1), T.edge n (entry q n) i ∧ p = q ++ [i] := by
  rw [paths] at hp
  obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact ⟨q,hq,i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2,rfl⟩

theorem path_length (hp : p ∈ T.paths n) : p.length = n+1 := by
  induction n generalizing p with
  | zero =>
    rw [paths] at hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    rfl
  | succ n ih =>
    obtain ⟨q,hq,_,_,_,rfl⟩ := decompose hp
    simp [ih hq]

theorem restrict_path (hp : p ∈ T.paths n) (hj : j ≤ n) : p.take (j+1) ∈ T.paths j := by
  induction hj generalizing p with
  | refl => rwa [List.take_of_length_le (path_length hp).le]
  | @step n h ih =>
    obtain ⟨q,hq,_,_,_,rfl⟩ := decompose hp
    rw [List.take_append_of_le_length (by rw [path_length hq]; exact Nat.succ_le_succ h)]
    exact ih hq

theorem terminal (hp : p ∈ T.paths n) : entry p n ∈ T.nodes n := by
  cases n with
  | zero =>
    rw [paths] at hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact hi
  | succ n =>
    obtain ⟨q,hq,i,hi,_,rfl⟩ := decompose hp
    simpa [entry,List.getElem?_append_right (path_length hq).le,path_length hq] using hi

theorem step (hp : p ∈ T.paths n) (hj : j < n) :
    T.edge j (entry p j) (entry p (j+1)) := by
  have he : ∀ i ≤ j+1, entry p i = entry (p.take (j+1+1)) i := by
    intro i hi
    simp [entry,Nat.lt_succ_of_le hi]
  rw [he j (Nat.le_succ _),he _ le_rfl]
  obtain ⟨q,hq,i,_,h,e⟩ := decompose (restrict_path hp hj)
  have hl := path_length hq
  rw [e]
  simpa [entry,List.getElem?_append_left (show j < q.length by omega),
    List.getElem?_append_right hl.le,hl] using h

theorem take_mono {p q : List ℕ} (h : p ≤ q) (k : ℕ) : p.take k ≤ q.take k := by
  induction k generalizing p q with
  | zero => simp
  | succ k ih =>
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    cases p <;> cases q
    · exact le_rfl
    · exact (List.nil_lt_cons _ _).le
    · exact False.elim (List.not_lex_nil h)
    · rcases List.cons_lt_cons_iff.mp h with h|⟨rfl,ht⟩
      · exact (List.cons_lt_cons_iff.mpr (Or.inl h)).le
      · rcases (ih ht.le).eq_or_lt with he|he
        · rw [List.take_succ_cons,List.take_succ_cons,he]
        · exact (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,he⟩)).le

variable (T) (alive : ∀ n, (T.paths n).Nonempty)
def first (n : ℕ) := (T.paths n).min' (alive n)

theorem first_mem (n : ℕ) : T.first alive n ∈ T.paths n := Finset.min'_mem _ _

theorem stabilizes (j : ℕ) : ∃ i, ∀ᶠ n in atTop, entry (T.first alive n) j = i := by
  classical
  let u := fun n => (T.first alive n).take (j+1)
  let S := (T.paths j).filter fun p => ∃ n ≥ j, u n = p
  have hu (n : ℕ) (hn : j ≤ n) : u n ∈ S :=
    Finset.mem_filter.mpr ⟨restrict_path (first_mem T alive n) hn,n,hn,rfl⟩
  have hS : S.Nonempty := ⟨_,hu j le_rfl⟩
  obtain ⟨m,hm,he⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
  refine ⟨entry (u m) j, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hle : T.first alive m ≤ (T.first alive n).take (m+1) :=
    Finset.min'_le _ _ (restrict_path (first_mem T alive n) hn)
  have heq : u n = u m := by
    apply le_antisymm
    · rw [he]; exact S.le_max' _ (hu n (hm.trans hn))
    · simpa [u,List.take_take,min_eq_left (Nat.succ_le_succ hm)] using take_mono hle (j+1)
  rw [← heq]
  simp [u,entry]

end Tree
end Witsenhausen

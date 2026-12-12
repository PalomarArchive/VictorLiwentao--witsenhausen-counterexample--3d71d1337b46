module
public import SolvedProblems.WitsenhausenFiniteWords
public import SolvedProblems.WitsenhausenPaths

/-! The list of all admissible thresholds. The convergence argument works
with any ordering (and with repetitions), so it applies in particular to
a complete list in description order. The construction by finiteness below
is noncomputable. It makes no claim about the cost of the sign tests. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Set

open MeasureTheory
open scoped Classical

structure Catalogue (B : ℕ) where
  ids : ℕ → Finset ℕ
  decode : ℕ → ℕ → ℝ → ℝ
  exact_list : ∀ n A, Admissible B n A ↔ ∃ i ∈ ids n, decode n i = A

theorem catalogue_exists (B : ℕ) : Nonempty (Catalogue B) := by
  have h (n : ℕ) : ∃ I : Finset ℕ, ∃ a : ℕ → ℝ → ℝ,
      ∀ A, Admissible B n A ↔ ∃ i ∈ I, a i = A := by
    let S := {A | Admissible B n A}
    let : Fintype S := (finite_admissible B n).fintype
    let e := Fintype.equivFin S
    let a (i : ℕ) : ℝ → ℝ := if hi : i < Fintype.card S then (e.symm ⟨i,hi⟩).val else 0
    refine ⟨Finset.range (Fintype.card S),a,fun A => ⟨fun ha => ?_,?_⟩⟩
    · let i := e ⟨A,ha⟩
      refine ⟨i,Finset.mem_range.mpr i.isLt,?_⟩
      rw [show a i = (e.symm i).val from dite_eq_left i.isLt]
      simp [i]
    rintro ⟨i,hi,rfl⟩
    have hlt := Finset.mem_range.mp hi
    unfold a
    rw [dite_eq_left hlt]
    exact (e.symm ⟨i,hlt⟩).property
  choose I a ha using h
  exact ⟨I,a,ha⟩

variable {lam σ : ℝ} {B : ℕ} (h : ParameterBox lam σ B) (c : Catalogue B)

theorem Catalogue.valid {n i : ℕ} (hi : i ∈ c.ids n) :
    MonotoneOn (c.decode n i) (window B n) ∧
    ∀ t ∈ window B n, |c.decode n i t| ≤ K B n ∧
      growth B (32*(B:ℝ)^4) t (c.decode n i t) := by
  obtain ⟨_,_,_,_,_,_,_,hm,ht⟩ := (c.exact_list n _).mpr ⟨i,hi,rfl⟩
  exact ⟨hm,ht⟩

include h in
theorem Catalogue.covers {f g b : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) :
    ∃ i ∈ c.ids n, risk lam σ B n (c.decode n i) ≤ (value lam σ).toReal + tau B n^26 ∧
      ∀ t ∈ window B n, dist (c.decode n i t) (b t) ≤ tau B n^60 := by
  obtain ⟨A,ha,he,_,_,hc⟩ := uniform_approximation h hf hg opt hu n
  obtain ⟨i,hi,rfl⟩ := (c.exact_list n A).mp ha
  exact ⟨i,hi,sub_le_iff_le_add'.mp hc,he⟩

include h in
theorem Catalogue.cover (n : ℕ) :
    ∃ i ∈ c.ids n, risk lam σ B n (c.decode n i) ≤ (value lam σ).toReal + tau B n^26 := by
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal h.lam_pos h.sigma
  obtain ⟨b,_,_,_,he⟩ := optimal_representation h.lam_pos h.sigma hf.measurable hg ho
  obtain ⟨i,hi,hr,_⟩ := c.covers h hf.measurable hg ho he n
  exact ⟨i,hi,hr⟩

include h in
theorem Catalogue.precision (p n : ℕ) (hp : p ≤ (n+1)^2) :
    ∃ i ∈ c.ids n, risk lam σ B n (c.decode n i) ≤ (value lam σ).toReal + (1/2:ℝ)^p := by
  obtain ⟨i,hi,hu⟩ := c.cover h n
  refine ⟨i,hi,hu.trans (add_le_add le_rfl ?_)⟩
  have ht : p ≤ height B n ^ 2 := hp.trans (Nat.pow_le_pow_left (by unfold height; omega) 2)
  have hn := tau_pow B n (show 1 ≤ 26 by decide)
  rw [pow_one] at hn
  apply hn.trans
  rw [tau_eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ht

def Catalogue.lists (c : Catalogue B) (h : ParameterBox lam σ B) (q : ℕ → ℕ → ℚ) : Lists where
  words := c.ids
  live n := by obtain ⟨i,hi,_⟩ := c.cover h n; exact ⟨i,hi⟩
  score := q
  linked n i j := decide (∀ t ∈ window B n,
    dist (c.decode n i t) (c.decode (n+1) j t) ≤ tau B n ^ 48)

def ScoreBound (lam σ : ℝ) (c : Catalogue B) (q : ℕ → ℕ → ℚ) : Prop :=
  ∀ n i, i ∈ c.ids n → |(q n i:ℝ) - risk lam σ B n (c.decode n i)| ≤ tau B n^16

theorem Catalogue.accurate {q : ℕ → ℕ → ℚ} (hs : ScoreBound lam σ c q) :
    Accurate lam σ B (32*(B:ℝ)^4) (c.lists h q) c.decode := by
  have hp : 0 < B := by exact_mod_cast h.pos
  refine ⟨hp,fun _ _ hi => (c.valid hi).1,fun _ _ hi t ht => ((c.valid hi).2 t ht).2,
    hs,c.cover h,?_⟩
  intro n i j _ _
  exact decide_eq_true_iff

end Witsenhausen.Grid

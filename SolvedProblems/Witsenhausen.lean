module
public import SolvedProblems.WitsenhausenStopping
public import SolvedProblems.WitsenhausenCatalogue
public import SolvedProblems.WitsenhausenExact
public import SolvedProblems.WitsenhausenBits

/-! # ProofAtlas 380 — the scalar Gaussian control problem

The existence and representation theorems are unconditional for positive
parameters. Theorem counting_skipped_intervals proves Lemma 2.2 for every
optimal inverse threshold in the stated parameter box. Grid.uniform_approximation
proves Proposition 3.1. Grid.Catalogue covers every optimum and meets
the precision bound independently of scoring. Score.scores_accurate proves
the rational score inequality. Theorem value_selection proves the
mathematical value, selection, path and stopping results with those scores.
Grid.description_bits bounds storage. Score.certified_output supplies a
rational interval and finite controllers. Score.Exact.rational_output proves
correctness of executable scoring and minimization on a complete retained
list. Generation of such lists, sign tests and time bounds are still open.
Index n here denotes level n + 1 in the paper.
-/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Filter Topology Set

/-- Uniform approximation for a given list.
The threshold is identified by the optimizer's law, including at jumps. -/
def CoversOptima (lam σ : ℝ) (B : ℕ) (L : Lists) (A : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ f g, Measurable f → Measurable g → cost lam σ f g = value lam σ →
    ∀ b, Monotone b → (∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) →
    Covered lam σ B L A b

/-- Uniform threshold approximation implies both cost-coverage obligations
used by the search. The hypothesis mentions no scores or candidate costs. -/
theorem coverage_from_thresholds {lam σ : ℝ} {B : ℕ} {L : Lists} {A : ℕ → ℕ → ℝ → ℝ}
    (h : ParameterBox lam σ B)
    (hm : ∀ n i, i ∈ L.words n → MonotoneOn (A n i) (Icc (-radius B n) (radius B n)))
    (hu : ∀ f g, Measurable f → Measurable g → cost lam σ f g = value lam σ →
      ∀ b : ℝ → ℝ, Monotone b → (∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) →
      ∀ n, ∃ i ∈ L.words n, ∀ t ∈ Icc (-radius B n) (radius B n),
        dist (A n i t) (b t) ≤ tau B n^60) :
    CoversOptima lam σ B L A ∧
    ∀ n, ∃ i ∈ L.words n, risk lam σ B n (A n i) ≤ (value lam σ).toReal + tau B n^26 := by
  have hc : CoversOptima lam σ B L A := by
    intro f g hf hg opt b hb he n
    obtain ⟨i,hi,ha⟩ := hu f g hf hg opt b hb he n
    have hu' := (threshold_transfer h hf hg opt he n (hm n i hi) ha).2.2
    exact ⟨i,hi,sub_le_iff_le_add'.mp hu',ha⟩
  refine ⟨hc,fun n => ?_⟩
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal h.lam_pos h.sigma
  obtain ⟨b,hb,_,_,he⟩ := optimal_representation h.lam_pos h.sigma hf.measurable hg ho
  obtain ⟨i,hi,hr,_⟩ := hc _ _ hf.measurable hg ho b hb he n
  exact ⟨i,hi,hr⟩

variable {lam σ : ℝ} {B : ℕ} {C : ℝ} {L : Lists} {A : ℕ → ℕ → ℝ → ℝ}
    (hl : 0 < lam) (hs : 0 < σ) (h : Accurate lam σ B C L A)
    (hc : CoversOptima lam σ B L A)
include hl hs h hc

/-- Every optimal policy is recovered, up to null sets, if the paper's
finite-list estimates are established. See also Accurate.infinite for
the direction from paths to optima. -/
theorem all_optima {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ho : cost lam σ f g = value lam σ) :
    ∃ x b, (L.tree B).Infinite x ∧ Converges lam σ B (fun n => A n (x n)) b ∧
      f =ᵐ[normal] inverse b ∧ g =ᵐ[volume] bayes (inverse b) := by
  obtain ⟨b,hm,he,hd,hu⟩ := optimal_representation hl hs hf hg ho
  obtain ⟨x,hx,ha⟩ := h.converse (hc f g hf hg ho b hm hu)
  exact ⟨x,b,hx,ha,he,hd⟩

theorem search :
    ∃ (alive : ∀ n, ((L.tree B).paths n).Nonempty) (bstar : ℝ → ℝ),
      Converges lam σ B (fun n => A n (Tree.entry ((L.tree B).first alive n) n)) bstar := by
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal hl hs
  obtain ⟨b,hm,_,_,hu⟩ := optimal_representation hl hs hf.measurable hg ho
  have hb := hc _ _ hf.measurable hg ho b hm hu
  exact ⟨h.alive hb,h.selected hb⟩

omit hl hs hc in
theorem precision (p n : ℕ) (hp : p ≤ (n+1)^2) :
    ∃ i ∈ L.words n,
      risk lam σ B n (A n i) ≤ (value lam σ).toReal + (1/2:ℝ)^p := by
  obtain ⟨i,hi,hu⟩ := h.cover n
  refine ⟨i,hi,hu.trans (add_le_add le_rfl ?_)⟩
  have ht : p ≤ height B n ^ 2 := hp.trans (by
    apply Nat.pow_le_pow_left
    unfold height
    omega)
  have hn := tau_pow B n (show 1 ≤ 26 by decide)
  rw [pow_one] at hn
  apply hn.trans
  rw [tau_eq]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ht

/-- Under uniqueness the finite diameter test eventually succeeds on a
nonempty set. Every surviving word then meets the requested accuracy. -/
theorem stopping (unique : UniqueEncoder lam σ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ j, K ≤ radius B j ∧ 4*tau B j^48 + 2*tau B j^48 < ε ∧
      ∀ᶠ m in atTop, j ≤ m ∧ Diameter L A B j m (4*tau B j^48) ∧
        ((L.tree B).survivors j m).Nonempty ∧
        ∀ i ∈ (L.tree B).survivors j m, ∀ f g, Measurable f → Measurable g →
          cost lam σ f g = value lam σ → ∀ b, Monotone b →
          (∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) →
          ∀ t ∈ Icc (-K) K, dist (A j i t) (b t) < ε := by
  obtain ⟨j,hj,he,hd⟩ := h.termination hl hs unique K ε hε
  obtain ⟨alive,_⟩ := search hl hs h hc
  refine ⟨j,hj,he,?_⟩
  filter_upwards [hd] with m hm
  refine ⟨hm.1,hm.2,(alive m).image _,?_⟩
  intro i hi f g hf hg ho b hb hu t ht
  exact (h.test_sound hm.1 hm.2 hi (hc f g hf hg ho b hb hu)
    ⟨(neg_le_neg hj).trans ht.1,ht.2.trans hj⟩).trans_lt he

namespace Grid
omit hl hs h hc
variable {lam₀ σ₀ : ℝ} {N : ℕ} (box : ParameterBox lam₀ σ₀ N) (c : Catalogue N) (q : ℕ → ℕ → ℚ)

theorem covers_optima : CoversOptima lam₀ σ₀ N (c.lists box q) c.decode := by
  intro f g hf hg ho b _ hu
  exact c.covers box hf hg ho hu

/-- Reduction of the mathematical value and path claims to the score
inequality. The concrete instantiation is in value_selection below. -/
theorem search_of_score_bound (hq : ScoreBound lam₀ σ₀ c q) :
    let L := c.lists box q
    (∀ n, |(value lam₀ σ₀).toReal - (L.v n : ℝ)| ≤ 2*((1/2 : ℝ)^((n+1+N+10)^2))^16) ∧
    (∃ (alive : ∀ n, ((L.tree N).paths n).Nonempty) (bstar : ℝ → ℝ),
      Converges lam₀ σ₀ N (fun n => c.decode n (Tree.entry ((L.tree N).first alive n) n)) bstar) ∧
    (∀ x, (L.tree N).Infinite x → ∃ b, Converges lam₀ σ₀ N (fun n => c.decode n (x n)) b) ∧
    (∀ f g, Measurable f → Measurable g → cost lam₀ σ₀ f g = value lam₀ σ₀ →
      ∃ x b, (L.tree N).Infinite x ∧ Converges lam₀ σ₀ N (fun n => c.decode n (x n)) b ∧
        f =ᵐ[normal] inverse b ∧ g =ᵐ[volume] bayes (inverse b)) := by
  have ha := c.accurate box hq
  have ho := covers_optima box c q
  exact ⟨ha.value_error,search box.lam_pos box.sigma ha ho,fun _ => ha.infinite,
    fun _ _ => all_optima box.lam_pos box.sigma ha ho⟩

end Grid

omit hl hs h hc
open Grid Score

/-- Mathematical assertions about the finite lists and rational scores
in Theorem 1.1. This separates the estimates and convergence from the
complexity claims. The order may be any fixed order of a complete listing. -/
structure ValueSelection {lam σ : ℝ} {B : ℕ} (box : ParameterBox lam σ B)
    (r : Inputs lam σ B) (d : Catalogue B) : Prop where
  value_estimate : ∀ n,
    |(value lam σ).toReal - ((d.lists box (scores box r d)).v n : ℝ)| ≤
      2*((1/2:ℝ)^((n+1+B+10)^2))^16
  precision : ∀ p n : ℕ, p ≤ (n+1)^2 → ∃ i ∈ d.ids n,
    risk lam σ B n (d.decode n i) ≤ (value lam σ).toReal + (1/2:ℝ)^p
  description_size : ∃ C : ℕ, ∀ p n : ℕ, n^2 < p → p ≤ (n+1)^2 →
    ∃ read : (Fin (C*p^2) → Bool) → ℝ → ℝ, ∀ A, Admissible B n A → ∃ v, read v = A
  executable : ∀ n i, i ∈ d.ids n →
    (∃ u : Exact.Pieces, u.Ordered (-radius B n) (radius B n) ∧ u.read = d.decode n i) ∧
    ∀ u : Exact.Pieces, u.Ordered (-radius B n) (radius B n) → u.read = d.decode n i →
      Exact.scoreQ B n (r.l n) (r.s n) (r.c n) u = scores box r d n i ∧
      ∀ z : ℚ, (Exact.decoderQ B n (r.c n) u z:ℝ) = finiteDecoder B n (r.c n) (d.decode n i) z
  finite_output : ∀ p n : ℕ, p ≤ (n+1)^2 →
    ∃ i ∈ d.ids n, scores box r d n i = (d.lists box (scores box r d)).v n ∧
      Certified lam σ B n p (scores box r d n i) (r.c n) (d.decode n i)
  selected :
    let T := (d.lists box (scores box r d)).tree B
    ∃ (alive : ∀ n, (T.paths n).Nonempty) (bstar : ℝ → ℝ),
      Converges lam σ B (fun n => d.decode n (Tree.entry (T.first alive n) n)) bstar
  paths : ∀ x, ((d.lists box (scores box r d)).tree B).Infinite x →
    ∃ b, Converges lam σ B (fun n => d.decode n (x n)) b
  complete : ∀ f g, Measurable f → Measurable g → cost lam σ f g = value lam σ →
    ∃ x b, ((d.lists box (scores box r d)).tree B).Infinite x ∧
      Converges lam σ B (fun n => d.decode n (x n)) b ∧
      f =ᵐ[normal] inverse b ∧ g =ᵐ[volume] bayes (inverse b)
  termination : UniqueEncoder lam σ → ∀ K ε : ℝ, 0 < ε →
    let L := d.lists box (scores box r d)
    ∃ j, K ≤ radius B j ∧ 4*tau B j^48 + 2*tau B j^48 < ε ∧
      ∀ᶠ m in atTop, j ≤ m ∧ Diameter L d.decode B j m (4*tau B j^48) ∧
        ((L.tree B).survivors j m).Nonempty ∧
        ∀ i ∈ (L.tree B).survivors j m, ∀ f g, Measurable f → Measurable g →
          cost lam σ f g = value lam σ → ∀ b, Monotone b →
            (∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) →
            ∀ t ∈ Icc (-K) K, dist (d.decode j i t) (b t) < ε

theorem value_selection (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B) :
    ValueSelection box r d := by
  have hs' := scores_accurate box r d
  obtain ⟨he,hsel,hpath,hall⟩ := search_of_score_bound box d _ hs'
  exact ⟨he,d.precision box,description_bits B,fun _ _ => Exact.listed box r d,
    fun _ _ => certified_output box r d,
    hsel,hpath,hall,stopping box.lam_pos box.sigma
    (d.accurate box hs') (covers_optima box d _)⟩

/-- No box, list, rate, optimal pair or scoring assumption is required
from the caller. Rational parameters can be used exactly at every level. -/
theorem positive_parameters (hlam : 0 < lam) (hσ : 0 < σ) :
    ∃ (N : ℕ) (box : ParameterBox lam σ N) (r : Inputs lam σ N) (d : Catalogue N),
      (RatVal lam → ∀ n, (r.l n:ℝ) = lam) ∧ (RatVal σ → ∀ n, (r.s n:ℝ) = σ) ∧
      ValueSelection box r d := by
  obtain ⟨N,box⟩ := parameter_box_exists hlam hσ
  obtain ⟨d⟩ := catalogue_exists N
  obtain ⟨r,hr,hr'⟩ := inputs_exist lam σ N
  exact ⟨N,box,r,d,hr,hr',value_selection box r d⟩

end Witsenhausen

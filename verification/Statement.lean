module
import Solution

/-! Regression tests for the public statement. These type checks re-use the
upstream proof. They do not supply any input lemmas to the proof modules. -/
open Witsenhausen Witsenhausen.Grid Witsenhausen.Score
open MeasureTheory ProbabilityTheory Filter Topology

example {lam σ : ℝ} (hl : 0 < lam) (hs : 0 < σ) :
    ∃ (N : ℕ) (box : ParameterBox lam σ N) (r : Inputs lam σ N) (d : Catalogue N),
      (RatVal lam → ∀ n, (r.l n : ℝ) = lam) ∧
      (RatVal σ → ∀ n, (r.s n : ℝ) = σ) ∧ ValueSelection box r d :=
  positive_parameters hl hs

example (lam σ : ℝ) :
    value lam σ =
      ⨅ f : {f : ℝ → ℝ // Measurable f}, ⨅ g : {g : ℝ → ℝ // Measurable g},
        cost lam σ f.val g.val := rfl

example (lam σ : ℝ) (f g : ℝ → ℝ) :
    cost lam σ f g =
    ENNReal.ofReal lam *
      (∫⁻ s, ENNReal.ofReal ((f s - σ*s)^2) ∂(gaussianReal 0 1)) +
      (∫⁻ s, ∫⁻ n, ENNReal.ofReal ((f s - g (f s + n))^2)
        ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)) := rfl

variable {lam σ : ℝ} {B : ℕ} (box : ParameterBox lam σ B)
  (r : Inputs lam σ B) (d : Catalogue B)

example (n : ℕ) :
    |(value lam σ).toReal - ((d.lists box (scores box r d)).v n : ℝ)| ≤
      2*((1/2:ℝ)^((n+1+B+10)^2))^16 :=
  (value_selection box r d).value_estimate n

example :
    let T := (d.lists box (scores box r d)).tree B
    ∃ (alive : ∀ n, (T.paths n).Nonempty) (bstar : ℝ → ℝ),
      Converges lam σ B (fun n => d.decode n (Tree.entry (T.first alive n) n)) bstar :=
  (value_selection box r d).selected

example (x : ℕ → ℕ) (hx : ((d.lists box (scores box r d)).tree B).Infinite x) :
    ∃ b, Converges lam σ B (fun n => d.decode n (x n)) b :=
  (value_selection box r d).paths x hx

example (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) :
    ∃ x b, ((d.lists box (scores box r d)).tree B).Infinite x ∧
      Converges lam σ B (fun n => d.decode n (x n)) b ∧
      f =ᵐ[normal] inverse b ∧ g =ᵐ[volume] bayes (inverse b) :=
  (value_selection box r d).complete f g hf hg opt

example (a : ℕ → ℝ → ℝ) (b : ℝ → ℝ) :
    Converges lam σ B a b ↔
      let F := fun n => encode (radius B n) (a n)
      TendstoLocallyUniformly a b atTop ∧
      Monotone b ∧ Measurable (inverse b) ∧ Measurable (bayes (inverse b)) ∧
      (∀ᵐ s ∂normal, Tendsto (fun n => F n s) atTop (𝓝 (inverse b s))) ∧
      Tendsto (fun n => ∫ s, (F n s - inverse b s)^2 ∂normal) atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n => bayes (F n)) (bayes (inverse b)) atTop ∧
      cost lam σ (inverse b) (bayes (inverse b)) = value lam σ := Iff.rfl

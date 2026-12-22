module
public import SolvedProblems.WitsenhausenOptima

/-!
# The minimum cost and all optimal controls in Witsenhausen's problem

The statements agree with `Challenge.lean`, which contains every definition they use. The
proofs are in `SolvedProblems`. The module `WitsenhausenOptima` derives them from the theorem
`Witsenhausen.value_selection`.
-/

@[expose] public section
namespace WitsenhausenProblem
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### The results -/

variable {lam σ : ℝ} {B : ℕ}

/-- The construction is available for all positive parameters. The theorems below hold for
every choice of the bound, the approximations and the list. -/
theorem construction_exists (hl : 0 < lam) (hs : 0 < σ) :
    ∃ B : ℕ, ParameterBound lam σ B ∧ Nonempty (Inputs lam σ B) ∧ Nonempty (Catalogue B) := by
  exact exists_construction hl hs

/-- **Minimum cost.** The minimum cost `V` is finite. At each level there are finitely many
admissible thresholds and their least score `v n` is a rational number. It satisfies
`v n - 2 τ^16 ≤ V ≤ v n + τ^16` with `τ = 2^(-(n + B + 11)²)`, and `v n` tends to `V`. -/
theorem minimum_cost (box : ParameterBound lam σ B) (r : Inputs lam σ B) :
    optimum lam σ ≠ ⊤ ∧ ∃ v : ℕ → ℚ,
      (∀ n, {a | Admissible B n a}.Finite ∧
        IsLeast (score r n '' {a | Admissible B n a}) (v n)) ∧
      (∀ n, v n - 2 * tau B n ^ 16 ≤ (optimum lam σ).toReal ∧
        (optimum lam σ).toReal ≤ v n + tau B n ^ 16) ∧
      Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (optimum lam σ).toReal) := by
  exact cost_estimate box r

/-- **Nearly optimal controls from one level.** A threshold of least score at level `n`
gives two Borel controls whose cost exceeds the minimum by at most `2^(-(n + 1)²)`. The
denominator of the second control is positive on the window where it is used. -/
theorem near_optimal_controls (box : ParameterBound lam σ B) (r : Inputs lam σ B) (n : ℕ)
    {a : ℝ → ℝ} (ha : Admissible B n a)
    (hmin : ∀ a', Admissible B n a' → score r n a ≤ score r n a') :
    let u₁ : ℝ → ℝ := fun x => encode (radius B n) a (x/σ) - x
    let u₂ : ℝ → ℝ := fun z => -estimator B n (r.c n) a z
    Measurable u₁ ∧ Measurable u₂ ∧
      (∀ z : ℝ, |z| ≤ observationRadius B n → 0 < denominator B n (r.c n) a z) ∧
      objective lam σ u₁ u₂ ≤ optimum lam σ + ENNReal.ofReal ((1/2)^((n+1)^2)) := by
  exact level_controls box r n ha hmin

/-- **Selection of an optimal pair.** At every depth `n` there is a lexicographically first
path. The last thresholds of these paths converge to a limit `b`, and the Borel controls
`x ↦ inverse b (x/σ) - x` and `z ↦ -posteriorMean (inverse b) z` attain the minimum over all
Borel controls. Uniqueness of the optimal pair is not assumed. -/
theorem selected_controls_optimal (box : ParameterBound lam σ B) (r : Inputs lam σ B)
    (d : Catalogue B) :
    ∃ p : ℕ → List ℕ, (∀ n, IsFirstPath r d n (p n)) ∧
      ∃ b, IsThresholdLimit (fun n => d.threshold n ((p n).getD n 0)) b ∧
        Measurable (fun x => inverse b (x/σ) - x) ∧
        Measurable (fun z => -posteriorMean (inverse b) z) ∧
        objective lam σ (fun x => inverse b (x/σ) - x)
          (fun z => -posteriorMean (inverse b) z) = optimum lam σ := by
  exact selected_pair box r d

/-- **Every infinite path is optimal.** The thresholds along any infinite path converge, and
the limit gives a pair of Borel controls that attains the minimum. -/
theorem infinite_path_optimal (box : ParameterBound lam σ B) (r : Inputs lam σ B)
    (d : Catalogue B) {x : ℕ → ℕ} (hx : IsInfinitePath r d x) :
    ∃ b, IsThresholdLimit (fun n => d.threshold n (x n)) b ∧
      Measurable (fun y => inverse b (y/σ) - y) ∧
      Measurable (fun z => -posteriorMean (inverse b) z) ∧
      objective lam σ (fun y => inverse b (y/σ) - y)
        (fun z => -posteriorMean (inverse b) z) = optimum lam σ := by
  exact path_pair box r d hx

/-- **All optimal pairs, including ties.** Two Borel controls attain the minimum if and only
if they come from the limit of an infinite path. The first control is determined up to a null
set of the initial law and the second up to a Lebesgue null set. -/
theorem optimal_controls_iff (box : ParameterBound lam σ B) (r : Inputs lam σ B)
    (d : Catalogue B) {u₁ u₂ : ℝ → ℝ} (h₁ : Measurable u₁) (h₂ : Measurable u₂) :
    objective lam σ u₁ u₂ = optimum lam σ ↔
      ∃ x b, IsInfinitePath r d x ∧ IsThresholdLimit (fun n => d.threshold n (x n)) b ∧
        u₁ =ᵐ[prior σ] (fun y => inverse b (y/σ) - y) ∧
        u₂ =ᵐ[volume] (fun z => -posteriorMean (inverse b) z) := by
  exact all_pairs box r d h₁ h₂

end WitsenhausenProblem

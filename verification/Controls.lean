import Solution

/-! The public selection theorem in the original two-action coordinates.
Both costs use extended nonnegative integrals, including for policies of infinite cost. -/
noncomputable section
namespace Witsenhausen.Controls
open MeasureTheory ProbabilityTheory Witsenhausen.Grid Witsenhausen.Score
open scoped ENNReal

def prior (σ : ℝ) := gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))

def objective (lam σ : ℝ) (u₁ u₂ : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal lam * (∫⁻ x, ENNReal.ofReal ((u₁ x)^2) ∂prior σ) +
    ∫⁻ x, ∫⁻ n, ENNReal.ofReal ((x + u₁ x + u₂ (x + u₁ x + n))^2) ∂normal ∂prior σ

def optimum (lam σ : ℝ) : ℝ≥0∞ :=
  ⨅ u₁ : Policy, ⨅ u₂ : Policy, objective lam σ u₁.val u₂.val

theorem forward (lam σ : ℝ) {u₁ u₂ : ℝ → ℝ} (h₁ : Measurable u₁) (h₂ : Measurable u₂) :
    objective lam σ u₁ u₂ =
      cost lam σ (fun s => σ*s + u₁ (σ*s)) (fun z => -u₂ z) := by
  have hp : prior σ = normal.map (fun s => σ*s) := by
    simp [prior, normal, gaussianReal_map_const_mul]
  have hs : Measurable (fun s : ℝ => σ*s) := by fun_prop
  have hm : Measurable (fun x : ℝ =>
      ∫⁻ n, ENNReal.ofReal ((x + u₁ x + u₂ (x + u₁ x + n))^2) ∂normal) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  unfold objective cost estimation
  rw [hp, lintegral_map (by fun_prop) hs, lintegral_map hm hs]
  simp only [add_sub_cancel_left, sub_neg_eq_add]

theorem backward (lam : ℝ) {σ : ℝ} (hs : 0 < σ)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    objective lam σ (fun x => f (x/σ) - x) (fun z => -g z) = cost lam σ f g := by
  rw [forward lam σ (by fun_prop) (by fun_prop)]
  simp only [mul_div_cancel_left₀ _ hs.ne', add_sub_cancel, neg_neg]

theorem optimum_eq (lam : ℝ) {σ : ℝ} (hs : 0 < σ) :
    optimum lam σ = value lam σ := by
  apply le_antisymm
  · refine le_iInf fun ⟨f, hf⟩ => le_iInf fun ⟨g, hg⟩ => ?_
    change optimum lam σ ≤ cost lam σ f g
    rw [← backward lam hs hf hg]
    exact iInf₂_le (f := fun u₁ u₂ : Policy => objective lam σ u₁.val u₂.val)
      ⟨fun x => f (x/σ) - x, by fun_prop⟩ ⟨fun z => -g z, by fun_prop⟩
  · refine le_iInf fun ⟨u₁, h₁⟩ => le_iInf fun ⟨u₂, h₂⟩ => ?_
    change value lam σ ≤ objective lam σ u₁ u₂
    rw [forward lam σ h₁ h₂]
    exact iInf₂_le (f := fun f g : Policy => cost lam σ f.val g.val)
      ⟨fun s => σ*s + u₁ (σ*s), by fun_prop⟩ ⟨fun z => -u₂ z, by fun_prop⟩

/-- The last entry of the lexicographically first path at each depth
gives, in the limit, a minimizing pair in the original policy space. -/
theorem selected_controls {lam σ : ℝ} (hl : 0 < lam) (hs : 0 < σ) :
    ∃ (B : ℕ) (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B),
      ValueSelection box r d ∧
      let T := (d.lists box (scores box r d)).tree B
      ∃ (alive : ∀ n, (T.paths n).Nonempty) (b : ℝ → ℝ),
        Converges lam σ B (fun n => d.decode n (Tree.entry (T.first alive n) n)) b ∧
        Measurable (fun x => inverse b (x/σ) - x) ∧
        Measurable (fun z => -bayes (inverse b) z) ∧
        objective lam σ (fun x => inverse b (x/σ) - x) (fun z => -bayes (inverse b) z) =
          optimum lam σ := by
  obtain ⟨B, box, r, d, _, _, h⟩ := positive_parameters hl hs
  obtain ⟨alive, b, hb⟩ := h.selected
  refine ⟨B, box, r, d, h, alive, b, hb, ?_⟩
  obtain ⟨_, _, hf, hg, _, _, _, hcost⟩ := hb
  exact ⟨by fun_prop, by fun_prop, (backward lam hs hf hg).trans
    (hcost.trans (optimum_eq lam hs).symm)⟩

#print axioms forward
#print axioms backward
#print axioms optimum_eq
#print axioms selected_controls
end Witsenhausen.Controls

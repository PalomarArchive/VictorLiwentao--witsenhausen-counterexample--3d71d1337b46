module
public import SolvedProblems.WitsenhausenCompact
public import SolvedProblems.WitsenhausenBound

/-! Unconditional attainment for all positive parameters. Pointwise
action minimization replaces the rearrangement step of Section 2. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Filter Topology MeasureTheory Set
open scoped ENNReal

theorem minimizing_sequence (lam σ : ℝ) :
    ∃ u : ℕ → Policy, Antitone (fun n => reduced lam σ (u n).val) ∧
      reduced lam σ (u 0).val ≠ ⊤ ∧
      Tendsto (fun n => reduced lam σ (u n).val) atTop (𝓝 (value lam σ)) := by
  let S := {z | z ≠ (⊤ : ℝ≥0∞) ∧ ∃ f : Policy, reduced lam σ f.val = z}
  have hne : S.Nonempty := ⟨_,reduced_finite lam σ measurable_const (memLp_const (0:ℝ)),
    ⟨fun _ => 0,measurable_const⟩,rfl⟩
  have hval : value lam σ = sInf S := by
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨_,f,rfl⟩
      exact value_le lam σ f.property
    · rw [value_eq_reduced]
      refine le_iInf fun f => ?_
      by_cases h : reduced lam σ f.val = ⊤
      · exact h.symm ▸ le_top
      · exact sInf_le (show reduced lam σ f.val ∈ S from ⟨h,f,rfl⟩)
  obtain ⟨u,hu,ht,hs⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow S)
  choose F hF using fun n => (hs n).2
  refine ⟨F,?_⟩
  simp_rw [hF,hval]
  exact ⟨hu,(hs 0).1,ht⟩

/-- Existence over all Borel policies, with no search, smoothness,
boundedness, uniqueness or coverage assumptions. -/
theorem exists_optimal {lam σ : ℝ} (hl : 0 < lam) (hs : 0 < σ) :
    ∃ f : ℝ → ℝ, Monotone f ∧ Measurable (bayes f) ∧
      cost lam σ f (bayes f) = value lam σ := by
  obtain ⟨u,hu,h0,ht⟩ := minimizing_sequence lam σ
  have hc n := hu (Nat.zero_le n)
  have hg n := measurable_bayes (u n).property
  choose F hF using fun n => response_exists hl (hg n)
    (show cost lam σ (u n).val (bayes (u n).val) ≠ ⊤ from ne_top_of_le_ne_top h0 (hc n))
  have hm n := (hF n).mono hl hs
  have hb n := (hF n).bound hl (u n).property (hg n) h0 (hc n)
  obtain ⟨f,φ,hf,hφ,hlim⟩ := monotone_subsequence F hm _ hb
  have he n : reduced lam σ (F n) ≤ reduced lam σ (u n).val :=
    (best_decoder lam σ (hm n).measurable (hg n)).trans
      ((hF n).improves hl hs (u n).property)
  have hz : Tendsto (fun n => reduced lam σ (F n)) atTop (𝓝 (value lam σ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => value_le lam σ (hm n).measurable) he
  exact ⟨f,hf,measurable_bayes hf.measurable,
    optimal_limit hf.measurable (fun n => (hm (φ n)).measurable) hlim lam σ
      (hz.comp hφ.tendsto_atTop)⟩
end Witsenhausen

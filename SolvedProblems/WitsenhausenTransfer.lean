module
public import SolvedProblems.WitsenhausenCostTransfer

/-! The threshold estimate suffices for the error bounds. The input may
have arbitrary values outside the window. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set

theorem window_extension {R : ℝ} (hR : 0 ≤ R) {a : ℝ → ℝ} (hm : MonotoneOn a (Icc (-R) R)) :
    ∃ c : ℝ → ℝ, Monotone c ∧ EqOn c a (Icc (-R) R) ∧ encode R c = encode R a := by
  let p := fun t : ℝ => max (-R) (min R t)
  have hp (t : ℝ) : p t ∈ Icc (-R) R :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hmono : Monotone p := fun _ _ ht =>
    max_le_max le_rfl (min_le_min le_rfl ht)
  have hc : EqOn (a ∘ p) a (Icc (-R) R) := by
    intro t ht
    simp [p,min_eq_right ht.2,max_eq_right ht.1]
  refine ⟨a ∘ p,fun s t h => hm (hp s) (hp t) (hmono h),hc,?_⟩
  funext s
  have he : cut R (a ∘ p) s = cut R a s := by
    ext t
    by_cases ht : t ∈ Icc (-R) R
    · simp [cut,ht,p,min_eq_right ht.2,max_eq_right ht.1]
    · simp [cut,ht]
  rw [encode,encode,he]

variable {lam σ : ℝ} {B : ℕ} {f g b a : ℝ → ℝ}

/-- Proposition 3.1, transfer from uniform threshold error to forward
mean-square error and excess cost. The bound uses the original Gaussian
law, the actual conditional mean decoder, and the infimum over Borel pairs. -/
theorem threshold_transfer (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) (hma : MonotoneOn a (Icc (-radius B n) (radius B n)))
    (he : ∀ t ∈ Icc (-radius B n) (radius B n), dist (a t) (b t) ≤ tau B n^60) :
    (∫ s, (encode (radius B n) a s - f s)^2 ∂normal) ≤ (tau B n^28)^2 ∧
    0 ≤ risk lam σ B n a - (value lam σ).toReal ∧
      risk lam σ B n a - (value lam σ).toReal ≤ tau B n^26 := by
  obtain ⟨c,hm,hc,heq⟩ := window_extension (by unfold radius; positivity) hma
  have e : ∀ t ∈ Icc (-radius B n) (radius B n), |c t - b t| ≤ tau B n^60 := by
    intro t ht
    rw [hc ht,←Real.dist_eq]
    exact he t ht
  have ha := encoder_approximation h hf hg opt hu n hm.measurable (hm.monotoneOn _) e
  have hb := cost_approximation h hf hg opt hu n hm.measurable (hm.monotoneOn _) e
  rw [heq] at ha
  unfold risk at hb ⊢
  rw [heq] at hb
  exact ⟨ha,hb⟩

end Witsenhausen

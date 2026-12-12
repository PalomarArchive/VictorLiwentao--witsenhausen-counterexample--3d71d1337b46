module
public import SolvedProblems.WitsenhausenDecoderCost

/-! Certified output for exhaustive minimization of the level scores.
This proves the output guarantees of §6 independently of its faster
quantifier-elimination algorithm. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Grid MeasureTheory Set
open scoped ENNReal

variable {B n : ℕ} {lam σ c : ℝ} {a : ℝ → ℝ}

theorem output_scale {p : ℕ} (hp : p ≤ (n+1)^2) (B : ℕ) :
    4*tau B n^16 ≤ (1/2:ℝ)^p := by
  have he : p ≤ height B n ^ 2 := hp.trans (by apply Nat.pow_le_pow_left; unfold height; omega)
  have h₁ : tau B n ≤ (1/2:ℝ)^p := by
    rw [tau_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) he
  have h₂ := mul_le_mul_of_nonneg_right (tau_small B n) (tau_pos B n).le
  linarith [tau_pow B n (show 2 ≤ 16 by decide)]

/-- The interval uses rational endpoints. The denominator P₀ is positive
at both endpoints of the closed observation window as well as its interior.
The cost comparison includes the finite decoder and uses the original
extended-real cost. -/
structure Certified (lam σ : ℝ) (B n p : ℕ) (v c : ℚ) (a : ℝ → ℝ) : Prop where
  enclosure : (value lam σ).toReal ∈
    Icc ((v - 2*tauQ B n^16 : ℚ) : ℝ) ((v + tauQ B n^16 : ℚ) : ℝ)
  precision : (v + tauQ B n^16) - (v - 2*tauQ B n^16) ≤ (1/2:ℚ)^p
  valid : Admissible B n a
  window_rat : RatVal (scoreRadius B n)
  numerator : Poly (firstPoly B n c a)
  denominator : Poly (massPoly B n c a)
  positive : ∀ z, |z| ≤ scoreRadius B n → 0 < massPoly B n c a z
  measurable : Measurable (finiteDecoder B n c a)
  cost_bound : cost lam σ (encode (radius B n) a) (finiteDecoder B n c a) ≤
    value lam σ + ENNReal.ofReal ((1/2:ℝ)^p)

theorem certified_minimum (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {p : ℕ} (hp : p ≤ (n+1)^2) {i : ℕ} (hi : i ∈ d.ids n)
    (hi' : scores box r d n i = (d.lists box (scores box r d)).v n) :
    Certified lam σ B n p (scores box r d n i) (r.c n) (d.decode n i) := by
  have hs := scores_accurate box r d
  have hv := (d.accurate box hs).certificate n
  rw [←hi'] at hv
  have he := output_scale hp B
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  have ha : Admissible B n (d.decode n i) := (d.exact_list n _).mpr ⟨i,hi,rfl⟩
  have hq : RatVal (r.c n) := ⟨_,rfl⟩
  refine ⟨?_,?_,ha,(rat_radius B n).add ((show RatVal 16 from ⟨16,by norm_num⟩).mul
    (RatVal.nat _)),poly_first hr ha hq,poly_mass hr ha hq,
    fun z hz => (decoder_error ha (r.hc n) hz).1,decoder_measurable hr ha hq,?_⟩
  · rw [mem_Icc]
    push_cast
    exact hv
  · have h : 3*tau B n^16 ≤ (1/2:ℝ)^p := by linarith [show 0 ≤ tau B n^16 by positivity]
    unfold tau at h
    have h' : 3*tauQ B n^16 ≤ (1/2:ℚ)^p := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact h
    linarith
  apply (decoder_cost box ha (r.hc n) hq).trans
  rw [←ENNReal.ofReal_toReal (encoder_finite lam σ _ hr.le (d.decode n i)),
    ←ENNReal.ofReal_toReal (value_finite lam σ),
    ←ENNReal.ofReal_add ENNReal.toReal_nonneg (pow_nonneg (tau_pos B n).le _),
    ←ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change risk lam σ B n (d.decode n i) + _ ≤ _
  linarith [hv.1,(abs_le.mp (hs n i hi)).1,tau_pow B n (show 16 ≤ 58 by decide)]

theorem certified_output (box : ParameterBox lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {p : ℕ} (hp : p ≤ (n+1)^2) :
    ∃ i ∈ d.ids n, scores box r d n i = (d.lists box (scores box r d)).v n ∧
      Certified lam σ B n p (scores box r d n i) (r.c n) (d.decode n i) := by
  obtain ⟨i,hi,he⟩ := (d.lists box (scores box r d)).attained n
  exact ⟨i,hi,he,certified_minimum box r d hp hi he⟩

end Witsenhausen.Score

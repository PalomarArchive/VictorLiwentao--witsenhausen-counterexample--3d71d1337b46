module
public import SolvedProblems.WitsenhausenInputs

/-! Finite decoder from Section 6. We work directly on the unrelaxed grid,
so the bounds on retained words apply without a rounding loss. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Grid MeasureTheory Set
open scoped ENNReal

variable {B n : ℕ} {lam σ c : ℝ} {a : ℝ → ℝ}

def finiteDecoder (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) :=
  if |z| ≤ scoreRadius B n then firstPoly B n c a z / massPoly B n c a z else 0

theorem decoder_error (ha : Admissible B n a) (hc : |c-constant| ≤ rho (width B n))
    {z : ℝ} (hz : |z| ≤ scoreRadius B n) :
    0 < massPoly B n c a z ∧
      |finiteDecoder B n c a z - bayes (encode (radius B n) a) z| ≤
        2*(radius B n + 1)*tau B n^60 := by
  have hw := full_window ha hc
  have hr : 0 ≤ radius B n := by unfold radius; positivity
  have hn := pow_nonneg (tau_pos B n).le 60
  have hf : (1/2:ℝ)^(kernelRadius B n^2) ≤ Real.exp (-((scoreRadius B n + radius B n)^2/2)) := by
    rw [kernelRadius_eq]
    exact kernel_floor_dyadic _
  have h₁ := (eps_scale B n).trans (mul_le_mul_of_nonneg_right
    (hf.trans (mass_floor hr a hz)) hn)
  have h₂ : tau B n^60 ≤ 1/2 := (tau_pow B n (show 1 ≤ 60 by decide)).trans
    (by rw [pow_one]; exact tau_le B n)
  obtain ⟨hp,he,_⟩ := quotient_error hr (mass_pos (encode_mono _ _).measurable z)
    (first_bound hr a z) hn h₂ ((hw.pZero_error (in_window hz)).trans h₁)
    ((hw.pOne_error (in_window hz)).trans h₁)
  rw [finiteDecoder,ite_eq_left hz]
  exact ⟨hp,he⟩

theorem decoder_measurable (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    Measurable (finiteDecoder B n c a) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    ((poly_first hr ha hc).diff.continuous.measurable.div
      (poly_mass hr ha hc).diff.continuous.measurable) measurable_const

theorem decoder_scale (h : ParameterBox lam σ B) (n : ℕ) :
    (2*(radius B n+1)*tau B n^60)^2 + radius B n^2*(2*tau B n^124) ≤ tau B n^58 := by
  let R := radius B n
  let t := tau B n
  have hr : 64 ≤ R := (radius_large h (radius_bounds h n).1).1
  have ht : 0 < t := tau_pos _ _
  have hs : (R*t)^2 ≤ 1 := by
    have : 0 ≤ R := by linarith
    simpa using pow_le_pow_left₀ (show 0 ≤ R*t by positivity) (radius_scale B n) 2
  have h₁ : (2*(R+1))^2 ≤ 16*R^2 := by nlinarith
  have h₂ : t^124 ≤ t^120 := tau_pow _ _ (by decide)
  have h₃ : 18*t^60 ≤ 1 := by
    have hh : t^60 ≤ (1/2:ℝ)^5 := (tau_pow B n (by decide)).trans
      (pow_le_pow_left₀ ht.le (tau_le B n) _)
    linarith
  have h₄ : 18*(R*t)^2*t^60 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg ht.le 60)]
  change (2*(R+1)*t^60)^2 + R^2*(2*t^124) ≤ t^58
  linarith [mul_le_mul_of_nonneg_right h₄ (pow_nonneg ht.le 58),
    mul_le_mul_of_nonneg_right h₁ (pow_nonneg ht.le 120),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg R)]

end Witsenhausen.Score

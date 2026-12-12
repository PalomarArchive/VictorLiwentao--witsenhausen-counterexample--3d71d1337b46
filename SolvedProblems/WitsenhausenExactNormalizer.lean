module
public import SolvedProblems.WitsenhausenExactPi

/-! Compute the rounded normalizing constant by rational square
comparisons. All precision bounds include the error in π. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

def lower (y : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 =>
    let l := lower y k
    let m := l + (1/2:ℚ)^(k+1)
    if y*m^2 ≤ 1 then m else l

def normalizer (k : ℕ) := lower (2*piQ (k+1)) (k+1)

theorem root_test {y m : ℚ} (hy : 1 ≤ (y:ℝ)) (hm : 0 ≤ (m:ℝ)) :
    y*m^2 ≤ 1 ↔ (m:ℝ) ≤ (Real.sqrt y)⁻¹ := by
  have hs := Real.one_le_sqrt.mpr hy
  rw [←one_div,le_div_iff₀ (by linarith : 0 < Real.sqrt y)]
  have h0 : 0 ≤ (m:ℝ)*Real.sqrt y := mul_nonneg hm (Real.sqrt_nonneg _)
  have he : ((m:ℝ)*Real.sqrt y)^2 = (y:ℝ)*m^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith),mul_comm]
  have hc : y*m^2 ≤ 1 ↔ (y:ℝ)*(m:ℝ)^2 ≤ 1 := by norm_cast
  rw [hc,←he]
  constructor <;> intro h <;> nlinarith

theorem lower_bounds {y : ℚ} (hy : 1 ≤ (y:ℝ)) (k : ℕ) :
    0 ≤ (lower y k:ℝ) ∧ (lower y k:ℝ) ≤ (Real.sqrt y)⁻¹ ∧
      (Real.sqrt y)⁻¹ ≤ (lower y k:ℝ) + (1/2:ℝ)^k := by
  induction k with
  | zero =>
    rw [lower,Rat.cast_zero,pow_zero,zero_add]
    exact ⟨le_rfl,by positivity,inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hy)⟩
  | succ k ih =>
    let m := lower y k + (1/2:ℚ)^(k+1)
    have he : (m:ℝ) = (lower y k:ℝ) + (1/2:ℝ)^(k+1) := by simp [m]
    have hm : 0 ≤ (m:ℝ) := by rw [he]; exact add_nonneg ih.1 (by positivity)
    rw [lower]
    by_cases h : y*m^2 ≤ 1
    · rw [ite_eq_left h]
      refine ⟨hm,(root_test hy hm).mp h,?_⟩
      change _ ≤ (m:ℝ) + _
      rw [he,pow_succ]
      linarith [ih.2.2]
    · rw [ite_eq_right h]
      have h' := lt_of_not_ge (mt (root_test hy hm).mpr h)
      exact ⟨ih.1,ih.2.1,h'.le.trans_eq he⟩

theorem reciprocal_error {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ |x-y|/2 := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr hx
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hy
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have he : x-y = (a-b)*(a+b) := by
    unfold a b
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x),Real.sq_sqrt (by linarith : 0 ≤ y)]
  change |a⁻¹-b⁻¹| ≤ _
  rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp,abs_div,abs_sub_comm b a,
    abs_of_pos (mul_pos hp hq),he,abs_mul,abs_of_pos (add_pos hp hq)]
  apply (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans
  linarith [mul_le_mul_of_nonneg_left (show 2 ≤ a+b by linarith) (abs_nonneg (a-b))]

theorem normalizer_error (k : ℕ) : |(normalizer k:ℝ)-constant| ≤ (1/2:ℝ)^k := by
  let y := 2*piQ (k+1)
  have he : (y:ℝ) = 2*(piQ (k+1):ℝ) := by simp [y]
  have hπ := pi_error (k+1)
  have h : (1/2:ℝ)^(k+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy : 1 ≤ (y:ℝ) := by linarith [(abs_le.mp hπ).1,Real.pi_gt_three]
  obtain ⟨_,hl,hu⟩ := lower_bounds hy (k+1)
  have hc := reciprocal_error hy (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
  rw [he,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hc
  change |(lower y (k+1):ℝ) - (Real.sqrt (2*Real.pi))⁻¹| ≤ _
  apply (abs_sub_le _ (Real.sqrt y)⁻¹ _).trans
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  rw [←he] at hc
  linarith [show (1/2:ℝ)^(k+1) = (1/2:ℝ)^k*(1/2) from pow_succ _ _]

end Witsenhausen.Score.Exact

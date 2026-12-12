module
public import SolvedProblems.WitsenhausenFormula

/-! Small-denominator and geometric truncation estimates in §§4 and 6.
The error in the numerator is measured relative to the true mass. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory

theorem first_bound {R : ℝ} (hR : 0 ≤ R) (a : ℝ → ℝ) (z : ℝ) :
    |first (encode R a) z| ≤ R * mass (encode R a) z := by
  have hm := (encode_mono R a).measurable
  rw [first,mass,← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono (int_first hm z).abs ((int_kernel hm z).const_mul R)
  intro s
  change |encode R a s * kernel z (encode R a s)| ≤ R * kernel z (encode R a s)
  rw [abs_mul,abs_of_pos (kernel_pos _ _)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (encode_mem hR a s)) (kernel_pos _ _).le

theorem quotient_error {R p m P M ε : ℝ} (hr : 0 ≤ R) (hp : 0 < p)
    (hm : |m| ≤ R*p) (hε : 0 ≤ ε) (hu : ε ≤ 1/2)
    (hP : |P-p| ≤ p*ε) (hM : |M-m| ≤ p*ε) :
    0 < P ∧ |M/P-m/p| ≤ 2*(R+1)*ε ∧
      |M^2/P-m^2/p| ≤ 8*(R+1)^2*p*ε := by
  have hd : p/2 ≤ P := by
    linarith [(abs_le.mp hP).1,mul_le_mul_of_nonneg_left hu hp.le]
  have hv : 0 < P := by linarith
  have hb : |m/p| ≤ R := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hm
  have hc : |M| ≤ (R+1)*p := by
    linarith [abs_sub_abs_le_abs_sub M m,mul_le_mul_of_nonneg_left hu hp.le]
  have he : |M/P-m/p| ≤ 2*(R+1)*ε := by
    rw [show M/P-m/p = ((M-m)-(m/p)*(P-p))/P by field_simp; ring,
      abs_div,abs_of_pos hv,div_le_iff₀ hv]
    apply le_trans (abs_sub _ _)
    rw [abs_mul]
    linarith [mul_le_mul hb hP (abs_nonneg _) hr,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(R+1)*ε by positivity)]
  refine ⟨hv,he,?_⟩
  rw [show M^2/P-m^2/p = M*(M/P-m/p)+(M-m)*(m/p) by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul hc he (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hM hb (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (show R ≤ (R+1)^2 by nlinarith) (mul_nonneg hp.le hε)
  linarith [show 0 ≤ (R+1)^2*p*ε by positivity]

def geometric (P M d : ℝ) (N : ℕ) :=
  M^2/d * ∑ j ∈ Finset.range (N+1), (1-P/d)^j

theorem geometric_error {P M d : ℝ} (hP : 0 < P) (hd : 0 < d)
    (he : |1-P/d| ≤ 1/4) (N : ℕ) :
    |geometric P M d N - M^2/P| ≤ (1/4:ℝ)^(N+1) * (M^2/P) := by
  have hh : M^2/d = M^2/P * (1-(1-P/d)) := by field_simp; ring
  rw [geometric,hh,mul_assoc,mul_comm (1-(1-P/d)),geom_sum_mul_neg]
  rw [show M^2/P*(1-(1-P/d)^(N+1))-M^2/P = -((1-P/d)^(N+1)*(M^2/P)) by ring,
    abs_neg,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ M^2/P)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he _) (by positivity)

end Witsenhausen

module
public import SolvedProblems.WitsenhausenPartition
public import SolvedProblems.WitsenhausenScores
public import SolvedProblems.WitsenhausenArea

/-! A Gaussian tail majorant for the clipping error in Proposition 3.1.
We evaluate two exponential moments directly. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set

theorem height_large (B n : ℕ) : (11:ℝ) ≤ height B n ∧ (B:ℝ) ≤ height B n := by
  constructor <;> exact_mod_cast (by unfold height; omega)

theorem tau_small (B n : ℕ) : tau B n ≤ 1/4 := by
  rw [tau_eq, show (1:ℝ)/4 = (1/2)^2 by norm_num]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have : 11 ≤ height B n := by unfold height; omega
  nlinarith

theorem radius_scale (B n : ℕ) : radius B n * tau B n ≤ 1 := by
  have hb : B ≤ height B n := by unfold height; omega
  have hh : 11 ≤ height B n := by unfold height; omega
  have ht : height B n ≤ 2^height B n := (Nat.lt_two_pow_self).le
  have h : 32 * B^2 * height B n ≤ 2^(height B n ^ 2) := by
    calc
      _ ≤ 32 * (2^height B n)^2 * (2^height B n) := by gcongr; omega
      _ = 2^(5 + height B n*2 + height B n) := by rw [pow_add,pow_add,pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  rw [tau_eq,div_pow,one_pow,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  unfold radius
  exact_mod_cast h

def tailMajor (h s : ℝ) :=
  Real.exp (-((16*h-2)*(16*h))) * (Real.exp (16*h*s) + Real.exp (-(16*h)*s))

theorem tailMajor_nn (h s : ℝ) : 0 ≤ tailMajor h s := by unfold tailMajor; positivity

theorem tailMajor_dominates {h s : ℝ} (hh : 11 ≤ h) (hs : 16*h ≤ |s|) :
    (1+|s|)^2 ≤ tailMajor h s := by
  have h1 : 1 + |s| ≤ Real.exp |s| := by linarith [Real.add_one_le_exp |s|]
  have h2 : Real.exp (16*h*|s|) ≤ Real.exp (16*h*s)+Real.exp (-(16*h)*s) := by
    rcases le_total 0 s with hp|hp
    · rw [abs_of_nonneg hp]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hp,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  apply (pow_le_pow_left₀ (by positivity) h1 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le :
    Real.exp (-((16*h-2)*(16*h))) * _ ≤ _)
  rw [sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg (show 0 ≤ 16*h-2 by linarith) (sub_nonneg.mpr hs)]

theorem integrable_tailMajor (h : ℝ) : Integrable (tailMajor h) normal := by
  exact ((integrable_exp_mul_gaussianReal (16*h)).add
    (integrable_exp_mul_gaussianReal (-(16*h)))).const_mul _

theorem gaussian_exp (t : ℝ) : (∫ s, Real.exp (t*s) ∂normal) = Real.exp (t^2/2) := by
  change mgf (fun s : ℝ => s) normal t = _
  simp [normal,mgf_fun_id_gaussianReal]

theorem integral_tailMajor (B n : ℕ) :
    (∫ s, tailMajor (height B n) s ∂normal) ≤ 2*tau B n^124 := by
  let h : ℝ := height B n
  have hh : 11 ≤ h := (height_large B n).1
  have h₁ : Integrable (fun s => Real.exp (16*h*s)) normal := integrable_exp_mul_gaussianReal _
  have h₂ : Integrable (fun s => Real.exp (-(16*h)*s)) normal := integrable_exp_mul_gaussianReal _
  change (∫ s, tailMajor h s ∂normal) ≤ _
  unfold tailMajor
  rw [integral_const_mul,integral_add h₁ h₂,gaussian_exp,gaussian_exp,neg_sq,
    ← two_mul,mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hlow : Real.exp (-(h^2)) ≤ tau B n := by
    rw [tau_eq]
    have he : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    have hx : -(h^2) = (↑(height B n ^ 2) : ℝ) * (-1) := by simp [h]
    rw [hx,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hlow 124)
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  nlinarith

end Witsenhausen

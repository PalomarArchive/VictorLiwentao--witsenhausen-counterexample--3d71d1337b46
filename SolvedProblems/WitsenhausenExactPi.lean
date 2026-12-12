module
public import SolvedProblems.WitsenhausenExactScore

/-! A rational approximation of π using arctan(1/2) + arctan(1/3).
The uniform geometric remainder gives an explicit precision. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

def geometricSeries (n : ℕ) : Uni :=
  total (fun j => power (times (lit (-1)) (power variableX 2)) j) n

def atanQ (n : ℕ) (x : ℚ) := integrate (geometricSeries n) 0 x

def piQ (k : ℕ) := 4*(atanQ (k+3) (1/2) + atanQ (k+3) (1/3))

theorem geom_error {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) (n : ℕ) :
    |val real t (geometricSeries n) - 1/(1+t^2)| ≤ (1/2:ℝ)^n := by
  have h : val real t (geometricSeries n) * (1+t^2) = 1 - (-t^2)^n := by
    simpa [geometricSeries,val_X] using geom_sum_mul_neg (-t^2) n
  rw [←mul_div_cancel_right₀ (val real t (geometricSeries n)) (by positivity : 1+t^2 ≠ 0),
    ←sub_div,h,sub_right_comm,sub_self,zero_sub,abs_div,abs_neg,abs_pow,
    abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < 1+t^2)]
  exact (div_le_self (by positivity) (by nlinarith)).trans
    (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _)

theorem atan_error {x : ℚ} (hl : 0 ≤ (x:ℝ)) (hu : (x:ℝ) ≤ 1/2) (n : ℕ) :
    |(atanQ n x:ℝ)-Real.arctan x| ≤ (1/2:ℝ)^n := by
  have h : (atanQ n x:ℝ) = ∫ t in (0:ℝ)..(x:ℝ), val real t (geometricSeries n) := by
    simpa only [Rat.cast_zero,real,atanQ] using val_integrate real (geometricSeries n) 0 x
  have h' : (∫ t in (0:ℝ)..(x:ℝ), 1/(1+t^2)) = Real.arctan x := by
    rw [integral_one_div_one_add_sq,Real.arctan_zero,sub_zero]
  have hc : Continuous (fun t : ℝ => 1/(1+t^2)) := by fun_prop (disch := intro x; positivity)
  rw [h,←h',←intervalIntegral.integral_sub ((cont real _).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1/2:ℝ)^n) ?_).trans
  · rw [sub_zero,abs_of_nonneg hl]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  intro t ht
  rw [uIoc_of_le hl] at ht
  rw [Real.norm_eq_abs]
  exact geom_error ht.1.le (ht.2.trans hu) n

theorem pi_error (k : ℕ) : |(piQ k:ℝ)-Real.pi| ≤ (1/2:ℝ)^k := by
  have h₁ := abs_le.mp (atan_error (x := 1/2) (by norm_num) (by norm_num) (k+3))
  have h₂ := abs_le.mp (atan_error (x := 1/3) (by norm_num) (by norm_num) (k+3))
  have he := Real.arctan_inv_2_add_arctan_inv_3
  unfold piQ
  push_cast at *
  simp only [one_div,pow_add] at *
  apply abs_le.mpr
  constructor <;> linarith

end Witsenhausen.Score.Exact

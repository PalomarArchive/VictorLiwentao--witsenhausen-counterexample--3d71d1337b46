module
public import SolvedProblems.WitsenhausenCross
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The actual truncation in §4. We control the remainder on the complex
unit disk around each input and then apply Cauchy for its derivative. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

def ell (W : ℕ) := 100*W^2
def rho (W : ℕ) := (1/2:ℝ)^(ell W)

def series (W : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (ell W+1), (-x^2/2)^j/(j.factorial:ℝ)

def remainder (W : ℕ) (z : ℂ) :=
  Complex.exp (-z^2/2) - ∑ j ∈ Finset.range (ell W+1), (-z^2/2)^j/(j.factorial:ℂ)

theorem rem_bound (W : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 2*W) : ‖remainder W z‖ ≤ rho W := by
  let x := -z^2/2
  let k := ell W + 1
  have hx : ‖x‖ ≤ 2*(W:ℝ)^2 := by
    rw [show x = -z^2/2 from rfl,norm_div,norm_neg,norm_pow,Complex.norm_ofNat]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hz 2]
  have h1 : ‖x‖ / (k.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    unfold k ell
    push_cast
    nlinarith
  have h2 : Real.exp (4*‖x‖) ≤ (2:ℝ)^k := by
    calc
      _ ≤ Real.exp ((↑(8*W^2 : ℕ) : ℝ)*1) := by
        rw [Real.exp_le_exp]
        push_cast
        linarith
      _ ≤ (4:ℝ)^(8*W^2) := by
        rw [Real.exp_nat_mul]
        gcongr
        linarith [Real.exp_one_lt_three]
      _ = (2:ℝ)^(2*(8*W^2)) := by rw [pow_mul (2:ℝ) 2]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold k ell; omega)
  have h3 := (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 4*‖x‖) k).trans h2
  have h4 : ‖x‖^k/(k.factorial:ℝ) ≤ (1/2:ℝ)^k := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^k)
    rw [←mul_div_assoc,←mul_pow,←mul_pow,show (4:ℝ)*(1/2) = 2 by norm_num]
    exact h3
  apply (Complex.exp_bound' h1).trans
  apply (mul_le_mul_of_nonneg_right h4 (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [show k = ell W+1 from rfl,pow_succ,rho]
  linarith

theorem series_diff (W : ℕ) : Differentiable ℝ (series W) := by
  unfold series
  fun_prop

theorem series_error (W : ℕ) (hW : 1 ≤ W) (x : ℝ) (hx : |x| ≤ W) :
    |series W x - Real.exp (-x^2/2)| ≤ rho W ∧
    |deriv (series W) x - (-x)*Real.exp (-x^2/2)| ≤ rho W := by
  have hd : Differentiable ℂ (remainder W) := by unfold remainder; fun_prop
  have he (s : ℝ) : remainder W s = ((Real.exp (-s^2/2) - series W s : ℝ) : ℂ) := by
    unfold series remainder
    push_cast
    rfl
  have hx' : ‖(x:ℂ)‖ ≤ W := by simpa using hx
  have hW' : (1:ℝ) ≤ W := by exact_mod_cast hW
  constructor
  · have h := rem_bound W x (by linarith)
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at h
    exact h
  have hb : ‖deriv (remainder W) x‖ ≤ rho W := by
    apply le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ)<1) hd.diffContOnCl (C := rho W) ?_) (by rw [div_one])
    intro z hz
    apply rem_bound
    have ht := dist_triangle z (x:ℂ) 0
    rw [dist_zero_right,dist_zero_right,Metric.mem_sphere.mp hz] at ht
    linarith
  have h₁ : HasDerivAt (fun t : ℝ => Real.exp (-t^2/2)) ((-x)*Real.exp (-x^2/2)) x := by
    convert ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp) using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have h₂ := (hd (x:ℂ)).hasDerivAt.real_of_complex
  simp only [he,Complex.ofReal_re] at h₂
  have heq := h₂.unique (h₁.sub (series_diff W x).hasDerivAt)
  rw [abs_sub_comm,←heq]
  exact (Complex.abs_re_le_norm _).trans hb

end Witsenhausen.Score

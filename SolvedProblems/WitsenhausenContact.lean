module
public import SolvedProblems.WitsenhausenGridScale
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The single grid polynomial for every contact interval of an optimum. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Complex Metric Finset

variable {lam σ : ℝ} {B : ℕ} {f g : ℝ → ℝ}

def contact (lam σ : ℝ) (f : ℝ → ℝ) (R x : ℝ) :=
  deriv (normalized lam σ (bayes f)) (R*x)

theorem loss_disk (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 3*radius B n) :
    ‖entireLoss lam σ (bayes f) z‖ ≤ massBound B n := by
  let R := radius B n
  obtain ⟨h64,hb⟩ := radius_large h (radius_bounds h n).1
  change 64 ≤ R at h64
  change ‖z‖ ≤ 3*R at hz
  have hp : 0 < R := by linarith
  have h₁ : 1+‖z‖ ≤ R^2 := by nlinarith
  have h₂ : z.im^2 ≤ (3*R)^2 := (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_im_le_norm z).trans hz) 2)
  have h₃ : 32*(B:ℝ)^4*(1+‖z‖)^2 ≤ R^9 := by
    calc
      _ ≤ R*R^4*(R^2)^2 := by gcongr; linarith
      _ = _ := by ring
  have h₄ : R^9 ≤ Real.exp (9*R) := by
    rw [show (9:ℝ)*R = (↑(9:ℕ))*R by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp.le (by linarith [Real.add_one_le_exp R]) _
  apply (entireLoss_growth h hf opt z).trans
  apply le_trans (mul_le_mul_of_nonneg_right (h₃.trans h₄) (Real.exp_pos _).le)
  rw [←Real.exp_add]
  calc
    _ ≤ Real.exp ((↑(16*rNat B n^2 : ℕ) : ℝ)*1) := by
      rw [Real.exp_le_exp]
      push_cast
      rw [rNat_eq]
      change _ ≤ 16*R^2*1
      nlinarith
    _ ≤ (4:ℝ)^(16*rNat B n^2) := by
      rw [Real.exp_nat_mul]
      gcongr
      linarith [Real.exp_one_lt_three]
    _ = massBound B n := by
      rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,massBound]
      congr 1
      ring

theorem contact_disk (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (n : ℕ) (z : ℂ) (hz : z ∈ sphere (0:ℂ) 2) :
    ‖deriv (entireLoss lam σ (bayes f)) ((radius B n:ℂ)*z)‖ ≤ massBound B n := by
  have hd := entireLoss_differentiable lam σ (measurable_bayes hf) (noise_finite h.lam_pos h.sigma hf opt)
  have h64 := (radius_large h (radius_bounds h n).1).1
  apply le_trans (norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1) hd.diffContOnCl (C := massBound B n) ?_) (by rw [div_one])
  intro w hw
  apply loss_disk h hf opt
  have ht := dist_triangle w ((radius B n:ℂ)*z) 0
  rw [mem_sphere,dist_zero_right] at hz
  rw [dist_zero_right,dist_zero_right,mem_sphere.mp hw,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ radius B n),hz] at ht
  linarith

theorem coeff_limit (h : ParameterBox lam σ B) (n : ℕ) :
    massBound B n + mesh B n ≤ (2:ℝ)^(64*rNat B n^2) := by
  have ht : mesh B n ≤ 1 := pow_le_one₀ (tau_pos _ _).le (by linarith [tau_le B n])
  have hh : 11 ≤ height B n := by unfold height; omega
  have hr : 1 ≤ rNat B n := by have := rNat_lower h n; omega
  have hm : 1 ≤ massBound B n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ massBound B n*2 := by linarith
    _ = (2:ℝ)^(32*rNat B n^2+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem contact_approximation (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (n : ℕ) :
    let U := contact lam σ f (radius B n)
    ∃ a : ℕ → ℝ, (∀ j, (∃ m : ℤ, a j = mesh B n*m) ∧ |a j| ≤ (2:ℝ)^(64*rNat B n^2)) ∧
      ∃ e e' : ℝ, 0 ≤ e ∧ 0 ≤ e' ∧ e+e' ≤ tau B n^120 ∧
      ∀ x : ℝ, |x| ≤ 1 →
        |U x - realPoly (D B n) a x| ≤ e ∧
        |deriv U x - deriv (realPoly (D B n) a) x| ≤ e' := by
  intro U
  let F := entireLoss lam σ (bayes f)
  have hd : Differentiable ℂ F :=
    entireLoss_differentiable lam σ (measurable_bayes hf) (noise_finite h.lam_pos h.sigma hf opt)
  have hu (x : ℝ) : (deriv F ((radius B n:ℂ)*x)).re = U x := by
    rw [←Complex.ofReal_mul,(real_derivative hd (entireLoss_real _ _ (measurable_bayes hf))).2,
      Complex.ofReal_re]
    rfl
  have he : Differentiable ℂ (fun z => deriv F ((radius B n:ℂ)*z)) :=
    hd.deriv.comp (f := fun z : ℂ => (radius B n:ℂ)*z) (by fun_prop)
  have ht := tau_pos B n
  obtain ⟨a,ha,hp⟩ := approx (degree_pos h n) (show 0 < mesh B n from pow_pos ht _)
    (show 0 ≤ massBound B n by unfold massBound; positivity) he (contact_disk h hf opt n) hu
  have h0 : 0 ≤ error (D B n) (massBound B n) (mesh B n) := by
    unfold error massBound mesh
    positivity
  refine ⟨a,fun j => ⟨(ha j).1,(ha j).2.trans (coeff_limit h n)⟩,
    _,_,h0,mul_nonneg (Nat.cast_nonneg _) h0,?_,hp⟩
  simpa only [add_mul,one_mul] using error_scale h n

end Witsenhausen.Grid

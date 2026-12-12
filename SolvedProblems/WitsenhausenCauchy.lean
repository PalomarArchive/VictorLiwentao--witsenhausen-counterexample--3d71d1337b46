module
public import SolvedProblems.WitsenhausenCurvature

/-! Uniform Cauchy bound for the second derivative on the larger Jensen disk. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set MeasureTheory Metric

variable {lam σ B R : ℝ} {f g : ℝ → ℝ}

theorem radius_large (h : ParameterBox lam σ B) (hR : 32*B^2 ≤ R) :
    64 ≤ R ∧ B ≤ R := by
  constructor <;> nlinarith [h.size]

theorem exp_upper (h : ParameterBox lam σ B) (hR : 32*B^2 ≤ R)
    {z : ℂ} (hz : ‖z‖ ≤ 6*R) :
    2*(32*B^4*(1+‖z‖)^2*Real.exp (z.im^2/2)) ≤ Real.exp (32*R^2) := by
  obtain ⟨h64,hb⟩ := radius_large h hR
  have hp : 0 < R := by linarith
  have hB := h.pos
  have h1 : 1+‖z‖ ≤ R^2 := by nlinarith
  have h2 : z.im^2 ≤ (6*R)^2 := (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) 2)
  have h3 : 2*(32*B^4*(1+‖z‖)^2) ≤ R^9 := by
    calc
      _ = 64*B^4*(1+‖z‖)^2 := by ring
      _ ≤ R*R^4*(R^2)^2 := by gcongr
      _ = _ := by ring
  have h4 : R^9 ≤ Real.exp (9*R) := by
    rw [show (9:ℝ)*R = (↑(9:ℕ))*R by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp.le (by linarith [Real.add_one_le_exp R]) _
  rw [← mul_assoc 2]
  apply le_trans (mul_le_mul_of_nonneg_right (h3.trans h4) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem curvature_upper (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R)
    {t : ℝ} (ht : t ∈ Icc (-R) R) {w : ℂ} (hw : dist w (t:ℂ) ≤ 4*R) :
    ‖deriv (deriv (entireLoss lam σ (bayes f))) w‖ ≤ Real.exp (32*R^2) := by
  let F := entireLoss lam σ (bayes f)
  have hd : Differentiable ℂ F :=
    entireLoss_differentiable _ _ (measurable_bayes hf) (noise_finite h.lam_pos h.sigma hf opt)
  have bound (z : ℂ) (hz : z ∈ sphere w 1) : ‖F z‖ ≤ Real.exp (32*R^2)/2 := by
    have h1 := (radius_large h hR).1
    have ht' : ‖(t:ℂ)‖ ≤ R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le]; exact ht
    have hw' : ‖w‖ ≤ 5*R := by
      have hh := dist_triangle w (t:ℂ) 0
      rw [dist_zero_right,dist_zero_right] at hh
      linarith
    have hz' : ‖z‖ ≤ 6*R := by
      have hh := dist_triangle z w 0
      rw [dist_zero_right,dist_zero_right] at hh
      linarith [mem_sphere.mp hz]
    exact (entireLoss_growth h hf opt z).trans (by linarith [exp_upper h hR hz'])
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    2 (by norm_num : (0:ℝ)<1) hd.diffContOnCl bound
  norm_num [iteratedDeriv_succ,Nat.factorial] at hc
  unfold F at hc
  linarith

end Witsenhausen

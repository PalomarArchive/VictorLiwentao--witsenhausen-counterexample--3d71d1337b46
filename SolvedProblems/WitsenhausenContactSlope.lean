module
public import SolvedProblems.WitsenhausenContact

/-! Lipschitz bounds for extending the contact formula past a moved cut. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Complex Metric Finset

open Set
variable {lam σ B R : ℝ} {f g : ℝ → ℝ}

def Lip (U : ℝ → ℝ) (L x y : ℝ) :=
  ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, |U a - U b| ≤ L*|a-b|

theorem lip_of_bound {U : ℝ → ℝ} (hd : Differentiable ℝ U) {L : ℝ}
    (hb : ∀ t : ℝ, |t| ≤ 1 → ‖deriv U t‖ ≤ L) : Lip U L (-1) 1 := by
  intro a ha b hb'
  simpa only [Real.norm_eq_abs] using (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd t) (fun t ht => hb t (abs_le.mpr ht)) hb' ha

theorem unit_estimate (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) {t : ℝ} (ht : |t| ≤ R)
    (z : ℂ) (hz : z ∈ sphere (t:ℂ) 1) :
    ‖entireLoss lam σ (bayes f) z‖ ≤ R^9 := by
  obtain ⟨h64,hb⟩ := radius_large h hR
  have hp : 0 < R := by linarith
  have hp' := h.pos
  have ht' := dist_triangle z (t:ℂ) 0
  rw [dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,mem_sphere.mp hz] at ht'
  have hi := Complex.abs_im_le_norm (z-(t:ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,←dist_eq_norm,mem_sphere.mp hz] at hi
  have he : Real.exp (z.im^2/2) ≤ 2 := by
    apply le_trans (b := Real.exp (1/2))
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_abs z.im,abs_nonneg z.im]
    · apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      norm_num
  apply (entireLoss_growth h hf opt z).trans
  calc
    _ ≤ 32*R^4*(R^2)^2*2 := by gcongr; nlinarith
    _ = 64*R^8 := by ring
    _ ≤ R*R^8 := by gcongr
    _ = _ := by ring

theorem contact_regular (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) :
    let U := contact lam σ f R
    Differentiable ℝ U ∧ Lip U (R^12) (-1) 1 ∧ Lip (deriv U) (R^12) (-1) 1 := by
  intro U
  let H := normalized lam σ (bayes f)
  let F := entireLoss lam σ (bayes f)
  have hd : Differentiable ℂ F :=
    entireLoss_differentiable lam σ (measurable_bayes hf) (noise_finite h.lam_pos h.sigma hf opt)
  obtain ⟨_,h₁,h₂⟩ := normalized_smooth h.lam_pos h.sigma hf opt
  obtain ⟨h₃,h₄⟩ := real_derivative hd.deriv.deriv h₂
  have du (x : ℝ) : HasDerivAt U (deriv (deriv H) (R*x)*R) x := by
    simpa only [mul_one] using! (h₁ (R*x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul R)
  have du' (x : ℝ) :
      HasDerivAt (deriv U) (deriv (deriv (deriv H)) (R*x)*R*R) x := by
    rw [show deriv U = fun y => deriv (deriv H) (R*y)*R from funext fun y => (du y).deriv]
    simpa using ((h₃ (R*x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul R)).mul_const R
  have h64 := (radius_large h hR).1
  have hp : 0 < R := by linarith
  have ht (x : ℝ) (hx : |x| ≤ 1) : |R*x| ≤ R := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hx
  have hU : Differentiable ℝ U := fun x => (du x).differentiableAt
  refine ⟨hU,lip_of_bound hU ?_,lip_of_bound (fun x => (du' x).differentiableAt) ?_⟩
  · intro x hx
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 (by norm_num : (0:ℝ)<1) hd.diffContOnCl (unit_estimate h hf opt hR (ht x hx))
    norm_num [iteratedDeriv_succ,Nat.factorial] at hc
    rw [(du x).deriv,norm_mul,←Complex.norm_real,←h₂,Real.norm_eq_abs,abs_of_pos hp]
    calc
      _ ≤ (2*R^9)*R := by gcongr; rw [Complex.ofReal_mul]; exact hc
      _ = 2*R^10 := by ring
      _ ≤ R^2*R^10 := by gcongr; nlinarith
      _ = _ := by ring
  intro x hx
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    3 (by norm_num : (0:ℝ)<1) hd.diffContOnCl (unit_estimate h hf opt hR (ht x hx))
  norm_num [iteratedDeriv_succ,Nat.factorial] at hc
  rw [(du' x).deriv,norm_mul,norm_mul,←Complex.norm_real,←h₄,Real.norm_eq_abs,abs_of_pos hp]
  calc
    _ ≤ (6*R^9)*R*R := by gcongr; rw [Complex.ofReal_mul]; exact hc
    _ = 6*R^11 := by ring
    _ ≤ R*R^11 := by gcongr; linarith
    _ = _ := by ring

end Witsenhausen.Grid

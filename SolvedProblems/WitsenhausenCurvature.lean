module
public import SolvedProblems.WitsenhausenSecants
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.RealDeriv

/-! A quantitative real center for the Jensen disk. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set MeasureTheory

theorem real_derivative {F : ℂ → ℂ} {H : ℝ → ℝ}
    (h : Differentiable ℂ F) (he : ∀ t : ℝ, F t = H t) :
    Differentiable ℝ H ∧ ∀ t : ℝ, deriv F t = deriv H t := by
  have hd (t : ℝ) : DifferentiableAt ℝ H t := by
    have ha := (h (t:ℂ)).hasDerivAt.real_of_complex
    simp only [he,Complex.ofReal_re] at ha
    exact ha.differentiableAt
  refine ⟨hd,fun t => ?_⟩
  have ha := (h (t:ℂ)).hasDerivAt.comp_ofReal
  simp only [he] at ha
  exact ha.unique (hd t).hasDerivAt.ofReal_comp

variable {lam σ B R : ℝ} {f g : ℝ → ℝ}

theorem normalized_smooth (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) :
    let H := normalized lam σ (bayes f)
    let F := entireLoss lam σ (bayes f)
    Differentiable ℝ H ∧ Differentiable ℝ (deriv H) ∧
    ∀ t : ℝ, deriv (deriv F) t = deriv (deriv H) t := by
  have hd := entireLoss_differentiable lam σ (measurable_bayes hf) (noise_finite hl hs hf opt)
  obtain ⟨h₁,h₂⟩ := real_derivative hd (entireLoss_real _ _ (measurable_bayes hf))
  exact ⟨h₁,real_derivative hd.deriv h₂⟩

theorem curvature_center (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) :
    ∃ t ∈ Icc (-R) R, 1/(2*σ) ≤ deriv (deriv (normalized lam σ (bayes f))) t := by
  have hs := h.sigma
  have hb := h.pos
  have hl := h.lam_pos
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hR
  let H := normalized lam σ (bayes f)
  let G : ℝ → ℝ := fun t => H t - t^2/(4*σ)
  have bound (t : ℝ) : t^2/(4*σ) ≤ G t := by
    unfold G H
    have hlow := normalized_lower hl hs (bayes f) t
    have he : t^2/(2*σ) = t^2/(4*σ) + t^2/(4*σ) := by field_simp; ring
    linarith
  have h0 : G 0 < R^2/(4*σ) := by
    have hlarge : σ < R := by nlinarith [h.size,h.sigma_hi]
    have hz : G 0 ≤ 8*B^2 := by simpa [G,H] using normalized_zero h hf opt
    apply hz.trans_lt
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_left hlarge hp,mul_le_mul_of_nonneg_right hR hs.le]
  obtain ⟨h₁,h₂,_⟩ := normalized_smooth hl hs hf opt
  change Differentiable ℝ H at h₁
  change Differentiable ℝ (deriv H) at h₂
  have dg (t : ℝ) : HasDerivAt G (deriv H t - 2*t/(4*σ)) t := by
    apply (h₁ t).hasDerivAt.sub
    simpa using ((hasDerivAt_id' t).pow 2).div_const (4*σ)
  have ddg (t : ℝ) : HasDerivAt (deriv G) (deriv (deriv H) t - 1/(2*σ)) t := by
    rw [show deriv G = fun x => deriv H x - 2*x/(4*σ) from funext fun x => (dg x).deriv]
    apply (h₂ t).hasDerivAt.sub
    convert ((hasDerivAt_id' t).const_mul 2).div_const (4*σ) using 1
    field_simp
    ring
  by_contra! bad
  have hc : ConcaveOn ℝ (Icc (-R) R) G := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
      (fun t _ => (dg t).differentiableAt.differentiableWithinAt)
      (fun t _ => (ddg t).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv (deriv G) t ≤ 0
    rw [(ddg t).deriv]
    exact sub_nonpos.mpr (bad t ht).le
  have hu := hc.2 (left_mem_Icc.mpr (show -R ≤ R by linarith))
    (right_mem_Icc.mpr (show -R ≤ R by linarith))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2 * -R + 1/2 * R = 0 by ring] at hu
  have hn := bound (-R)
  rw [neg_sq] at hn
  linarith [bound R]

end Witsenhausen

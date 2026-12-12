module
public import SolvedProblems.WitsenhausenTaylor

/-! Quantitative simultaneous approximation of an entire function and
its derivative on [-1,1] by a polynomial on a prescribed grid. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Complex Metric Finset

def realPoly (k : ℕ) (a : ℕ → ℝ) (x : ℝ) := ∑ j ∈ range k, a j * x^j

def error (k : ℕ) (M δ : ℝ) : ℝ := 4*M*(3/4)^k + k*(δ*3)

theorem poly_re (k : ℕ) (a : ℕ → ℂ) (x : ℝ) :
    (poly k a x).re = realPoly k (fun j => (a j).re) x := by
  simp [poly,realPoly,re_sum,←Complex.ofReal_pow]

theorem poly_diff (k : ℕ) (a : ℕ → ℂ) :
    Differentiable ℂ (poly k a) := by
  unfold poly
  fun_prop

theorem approx {k : ℕ} (hk : 2 ≤ k) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hb : ∀ z ∈ sphere (0:ℂ) 2, ‖F z‖ ≤ M)
    {U : ℝ → ℝ} (hu : ∀ x : ℝ, (F x).re = U x) :
    ∃ a : ℕ → ℝ, (∀ j, (∃ m : ℤ, a j = δ*m) ∧ |a j| ≤ M + δ) ∧
      ∀ x : ℝ, |x| ≤ 1 →
        |U x - realPoly k a x| ≤ error k M δ ∧
        |deriv U x - deriv (realPoly k a) x| ≤ k * error k M δ := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  let b := rounded δ ∘ coeff F
  let a := fun j => (b j).re
  let G := fun z => F z - poly k b z
  have hG : Differentiable ℂ G := hd.sub (poly_diff _ _)
  have ha : (fun x : ℝ => (G x).re) = U - realPoly k a := by
    ext x
    simp only [G,sub_re,hu,poly_re,Pi.sub_apply,a]
  have hbound (z : ℂ) (hz : ‖z‖ ≤ 1 + (k:ℝ)⁻¹) : ‖G z‖ ≤ error k M δ := by
    have h2 : ‖z‖ ≤ 3/2 := by
      have hh := one_div_le_one_div_of_le (by norm_num) hk'
      rw [one_div] at hh
      linarith
    exact (norm_sub_le_norm_sub_add_norm_sub _ (poly k (coeff F) z) _).trans
      (add_le_add (tail hd hb hM k h2) (rounding hδ (by omega) _ hz))
  refine ⟨a,fun j => ⟨⟨⌊(coeff F j).re/δ⌋,?_⟩,?_⟩,fun x hx => ?_⟩
  · simp [a,b,rounded]
  · have hn : ‖coeff F j‖ ≤ M :=
      (coeff_bound hd hb j).trans (div_le_self hM (one_le_pow₀ (by norm_num)))
    apply (abs_re_le_norm (b j)).trans
    rw [show b j = coeff F j - (coeff F j - b j) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hn (grid_error hδ _))
  have hxx : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx
  constructor
  · rw [← Pi.sub_apply,← ha]
    exact (abs_re_le_norm _).trans (hbound _ (hxx.trans (by simp)))
  have hder := norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < (k:ℝ)⁻¹ by positivity) (hG.diffContOnCl (s := ball (x:ℂ) (k:ℝ)⁻¹))
    (C := error k M δ) (by
      intro z hz
      apply hbound
      have ht := dist_triangle z (x:ℂ) 0
      rw [dist_zero_right,dist_zero_right,mem_sphere.mp hz] at ht
      linarith)
  rw [div_inv_eq_mul,mul_comm] at hder
  have h₁ := (hd (x:ℂ)).hasDerivAt.real_of_complex
  simp only [hu] at h₁
  have h₂ := (poly_diff k b (x:ℂ)).hasDerivAt.real_of_complex
  simp only [poly_re] at h₂
  have h₃ := (hG (x:ℂ)).hasDerivAt.real_of_complex
  rw [ha] at h₃
  rw [← deriv_sub h₁.differentiableAt h₂.differentiableAt,h₃.deriv]
  exact (abs_re_le_norm _).trans hder

end Witsenhausen.Grid

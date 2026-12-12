module
public import SolvedProblems.WitsenhausenClip

/-! The middle estimate in Proposition 3.1 from its threshold error bound.
No derivative bound on the inverse encoder is required. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter
variable {lam σ : ℝ} {B : ℕ} {f g b a : ℝ → ℝ}

theorem encode_Lp {R : ℝ} (hR : 0 ≤ R) (a : ℝ → ℝ) : MemLp (encode R a) 2 normal :=
  MemLp.of_bound (encode_mono R a).measurable.aestronglyMeasurable R (ae_of_all _ fun s => by
    rw [Real.norm_eq_abs]; exact abs_le.mpr (encode_mem hR a s))

theorem clipping_error (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) : (∫ s, (encode (radius B n) b s - f s)^2 ∂normal) ≤ (tau B n^60)^2 := by
  let k : ℝ := height B n
  let R := radius B n
  have hR : 0 ≤ R := by unfold R radius; positivity
  have hk := height_large B n
  have hc := (optimal_clip h hf hg opt hu hk.1 hk.2).2
  have hd : ∀ᵐ s ∂normal, (encode R b s - f s)^2 ≤ (2*R)^2 * tailMajor k s := by
    filter_upwards [hc] with s hs
    by_cases hsmall : |s| ≤ 16*k
    · have he : encode R b s = f s := (hs.2 hsmall).2
      rw [he,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (tailMajor_nn _ _)
    have hx : |encode R b s| ≤ R := abs_le.mpr (encode_mem hR b s)
    have he : |encode R b s - f s| ≤ 2*R*(1+|s|) := by
      have hfs : |f s| ≤ R*(1+|s|) := hs.1
      linarith [hfs,abs_sub (encode R b s) (f s),mul_nonneg hR (abs_nonneg s)]
    rw [←sq_abs]
    apply le_trans (pow_le_pow_left₀ (abs_nonneg _) he 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (tailMajor_dominates hk.1 (le_of_not_ge hsmall)) (sq_nonneg _)
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((integrable_tailMajor k).const_mul ((2*R)^2)) hd)
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (integral_tailMajor B n) (sq_nonneg _))
  have hs : (R * tau B n)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hR (tau_pos B n).le) (radius_scale B n) 2
  have ht := pow_le_pow_left₀ (tau_pos B n).le (tau_small B n) 2
  have h₁ : 8*(R * tau B n)^2 * tau B n^2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (tau B n))]
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (tau B n^60))]

theorem encoder_approximation (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) (ha : Measurable a) (hma : MonotoneOn a (Icc (-radius B n) (radius B n)))
    (he : ∀ t ∈ Icc (-radius B n) (radius B n), |a t - b t| ≤ tau B n^60) :
    (∫ s, (encode (radius B n) a s - f s)^2 ∂normal) ≤ (tau B n^28)^2 := by
  let R := radius B n
  have hR : 0 ≤ R := by unfold R radius; positivity
  have hk := height_large B n
  have hm := (optimal_clip h hf hg opt hu hk.1 hk.2).1
  have hs := squared_area_bound hR ha hm.measurable hma (hm.monotoneOn _) he
  have ht := clipping_error h hf hg opt hu n
  let X := fun s => (encode R a s - encode R b s)^2
  let Y := fun s => (encode R b s - f s)^2
  have hi : Integrable X normal := ((encode_Lp hR a).sub (encode_Lp hR b)).integrable_sq
  have hj : Integrable Y normal :=
    ((encode_Lp hR b).sub (optimal_moment h.lam_pos hf opt).1).integrable_sq
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hi.add hj).const_mul 2) (ae_of_all _ fun s => by
      change (encode R a s - f s)^2 ≤ 2*(X s+Y s)
      unfold X Y
      nlinarith [sq_nonneg (encode R a s - 2*encode R b s + f s)]))
  simp only [integral_const_mul,Pi.add_apply]
  rw [integral_add hi hj]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by norm_num : (0:ℝ) ≤ 2))
  have h₁ : (R * tau B n)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hR (tau_pos B n).le) (radius_scale B n) 2
  have h₂ := pow_le_pow_left₀ (tau_pos B n).le (tau_small B n) 2
  have h₃ : 8*(R*tau B n)^2*tau B n^2+2*tau B n^64 ≤ 1 := by
    linarith [tau_pow B n (show 2 ≤ 64 by decide),
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg (tau B n))]
  linarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (tau B n^28))]

end Witsenhausen

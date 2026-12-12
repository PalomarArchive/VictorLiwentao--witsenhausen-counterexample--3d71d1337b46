module
public import SolvedProblems.WitsenhausenSubstitution

/-! All four input estimates for the quotient calculation in Lemma 4.1. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

def pZero (W : ℕ) (R c : ℝ) (a : ℝ → ℝ) (z : ℝ) :=
  substitute W R c a (fun t => series W (z-t)) (fun t => -deriv (series W) (z-t))

def pOne (W : ℕ) (R c : ℝ) (a : ℝ → ℝ) (z : ℝ) :=
  substitute W R c a (fun t => t*series W (z-t))
    (fun t => series W (z-t) - t*deriv (series W) (z-t))

def second (W : ℕ) (R c : ℝ) (a : ℝ → ℝ) :=
  substitute W R c a (fun t => t^2) (fun t => 2*t)

def cross (W : ℕ) (R c : ℝ) (a : ℝ → ℝ) :=
  ∫ t in Icc (-R) R, phi W c (a t)

theorem series_deriv_cont (W : ℕ) : Continuous (deriv (series W)) := by
  have h : ContDiff ℝ 1 (series W) := by unfold series; fun_prop
  exact h.continuous_deriv le_rfl

theorem shifted_deriv (W : ℕ) (z t : ℝ) : HasDerivAt
    (fun x => series W (z-x)) (-deriv (series W) (z-t)) t := by
  simpa using! (series_diff W (z-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub z)

variable {R c : ℝ} {W : ℕ} {a : ℝ → ℝ} (h : Window W R c a)
include h

theorem Window.shift {z t : ℝ} (hz : |z| + R ≤ W) (ht : t ∈ Icc (-R) R) :
    |series W (z-t) - kernel z t| ≤ rho W ∧
    |series W (z-t)| ≤ 2 ∧ |deriv (series W) (z-t)| ≤ 2*W := by
  have hx : |z-t| ≤ W := (abs_sub _ _).trans ((add_le_add le_rfl (abs_le.mpr ht)).trans hz)
  have hw : (1:ℝ) ≤ W := by exact_mod_cast h.large
  obtain ⟨he,hd⟩ := series_error W h.large _ hx
  rw [neg_div] at he hd
  have hk : |kernel z t| ≤ 1 := by rw [abs_of_pos (kernel_pos z t)]; exact kernel_le _ _
  refine ⟨he,?_,?_⟩
  · have h₁ := abs_sub_le (series W (z-t)) (kernel z t) 0
    rw [sub_zero,sub_zero] at h₁
    change |series W _ - kernel z t| ≤ _ at he
    linarith [rho_le W]
  have h₂ := abs_sub_le (deriv (series W) (z-t)) (-(z-t)*kernel z t) 0
  rw [sub_zero,sub_zero,abs_mul,abs_neg] at h₂
  change |deriv _ _ - (-(z-t))*kernel z t| ≤ _ at hd
  linarith [rho_le W,mul_le_mul hx hk (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) W)]

theorem Window.pZero_error {z : ℝ} (hz : |z| + R ≤ W) :
    |pZero W R c a z - mass (encode R a) z| ≤ budget W := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast h.large
  apply h.estimate (v := kernel z) (shifted_deriv W z)
    ((series_deriv_cont W).comp (continuous_const.sub continuous_id')).neg (by unfold kernel; fun_prop)
  · intro t ht
    rw [abs_neg]
    exact (h.shift hz ht).2.2.trans (by nlinarith)
  exact fun t ht => (h.shift hz ht).1.trans (le_mul_of_one_le_left (rho_pos _).le hw)

theorem Window.pOne_error {z : ℝ} (hz : |z| + R ≤ W) :
    |pOne W R c a z - first (encode R a) z| ≤ budget W := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast h.large
  unfold pOne first
  apply h.estimate (v := fun t => t * kernel z t)
  · intro t
    simpa only [one_mul,mul_neg,sub_eq_add_neg] using!
      (hasDerivAt_id' t).mul (shifted_deriv W z t)
  · exact ((series_diff W).continuous.comp (continuous_const.sub continuous_id')).sub
      (continuous_id'.mul ((series_deriv_cont W).comp (continuous_const.sub continuous_id')))
  · unfold kernel; fun_prop
  · intro t ht
    obtain ⟨_,h₁,h₂⟩ := h.shift hz ht
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply (add_le_add h₁ (mul_le_mul ((abs_le.mpr ht).trans h.width) h₂ (abs_nonneg _)
      (Nat.cast_nonneg _))).trans
    nlinarith
  intro t ht
  rw [←mul_sub,abs_mul]
  exact mul_le_mul ((abs_le.mpr ht).trans h.width) (h.shift hz ht).1
    (abs_nonneg _) (Nat.cast_nonneg _)

theorem Window.second_error :
    |second W R c a - ∫ s, (encode R a s)^2 ∂normal| ≤ budget W := by
  have hw : (1:ℝ) ≤ W := by exact_mod_cast h.large
  unfold second
  apply h.estimate (v := fun t => t^2)
  · intro t
    simpa using! (hasDerivAt_id' t).pow 2
  · fun_prop
  · fun_prop
  · intro t ht
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [(abs_le.mpr ht).trans h.width]
  intro t _
  rw [sub_self,abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (rho_pos _).le

theorem Window.cross_error :
    |cross W R c a - ∫ s, s * encode R a s ∂normal| ≤ budget W := by
  rw [cross,layer_cross h.pos h.mono]
  have hw : (1:ℝ) ≤ W := by exact_mod_cast h.large
  have hp := rho_pos W
  apply (h.change (G := fun x => phi W c x.2) (H := fun x => density x.2)
    ((cont_phi W c).comp continuous_snd) (cont_density.comp continuous_snd)
    (fun t ht => phi_bound h.large h.norm (h.size t ht))).trans
  have he : R ≤ (W:ℝ)^5 := h.width.trans (by
    simpa using pow_le_pow_right₀ hw (by decide : 1 ≤ (5:ℕ)))
  unfold budget
  nlinarith [mul_le_mul_of_nonneg_right he hp.le,mul_nonneg h.pos hp.le]

end Witsenhausen.Score

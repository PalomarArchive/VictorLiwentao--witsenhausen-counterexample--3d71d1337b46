module
public import SolvedProblems.WitsenhausenCells

/-! Rounding λ, σ, both moments and the quotient in the reduced-cost formula. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

structure Pair (A d x y : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  err : |x-y| ≤ d

namespace Pair
variable {A C d e x x' y y' : ℝ}

theorem of_error (ha : |y| ≤ A) (hd : |x-y| ≤ d) (h : d ≤ A) : Pair (2*A) d x y := by
  have h0 := (abs_nonneg _).trans ha
  have h1 := abs_sub_le x y 0
  rw [sub_zero,sub_zero] at h1
  exact ⟨by linarith,by linarith,hd⟩

theorem same (x : ℝ) : Pair |x| 0 x x := ⟨le_rfl,le_rfl,by simp⟩

theorem add (h : Pair A d x y) (g : Pair C e x' y') :
    Pair (A+C) (d+e) (x+x') (y+y') :=
  ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
   (abs_add_le _ _).trans (add_le_add h.right g.right),by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h.err g.err)⟩

theorem sub (h : Pair A d x y) (g : Pair C e x' y') :
    Pair (A+C) (d+e) (x-x') (y-y') :=
  ⟨(abs_sub _ _).trans (add_le_add h.left g.left),
   (abs_sub _ _).trans (add_le_add h.right g.right),by
    rw [show x-x'-(y-y') = (x-y)-(x'-y') by ring]
    exact (abs_sub _ _).trans (add_le_add h.err g.err)⟩

theorem mul (h : Pair A d x y) (g : Pair C e x' y') :
    Pair (A*C) (A*e+d*C) (x*x') (y*y') := by
  have hA := (abs_nonneg _).trans h.left
  have hd := (abs_nonneg _).trans h.err
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul h.left g.left (abs_nonneg _) hA
  · rw [abs_mul]
    exact mul_le_mul h.right g.right (abs_nonneg _) hA
  rw [show x*x'-y*y' = x*(x'-y')+(x-y)*y' by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h.left g.err (abs_nonneg _) hA)
    (mul_le_mul h.err g.right (abs_nonneg _) hd)

end Pair

def combine (l s u v q : ℝ) := (1+l)*u - 2*l*s*v + l*s^2 - q

theorem combine_bound {R e l l' s s' u u' v v' q q' : ℝ} (hr : 64 ≤ R) (he : 0 ≤ e)
    (hl : Pair (2*R) e l' l) (hs : Pair (2*R) e s' s)
    (hu : Pair (2*R^2) e u' u) (hv : Pair (2*R^2) e v' v)
    (hq : |q'-q| ≤ 5*R^2*e) :
    |combine l' s' u' v' q' - combine l s u v q| ≤ 64*R^3*e := by
  have hu' := ((Pair.same 1).add hl).mul hu
  have hv' := (((Pair.same 2).mul hl).mul hs).mul hv
  have hw := hl.mul (hs.mul hs)
  have h := ((hu'.sub hv').add hw).err
  rw [abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  unfold combine
  rw [sq,sq,show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) from fun _ _ _ _ => by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add h hq).trans
  have h₁ : 1 ≤ R := by linarith
  have h₂ := pow_le_pow_right₀ h₁ (by decide : 2 ≤ (3:ℕ))
  have h₃ := pow_le_pow_right₀ h₁ (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at h₃
  linarith [mul_le_mul_of_nonneg_right h₂ he,mul_le_mul_of_nonneg_right h₃ he,
    mul_le_mul_of_nonneg_right (h₁.trans h₃) he]

theorem final_scale {B n : ℕ} (hr : 64 ≤ radius B n) :
    64*radius B n^3*tau B n^32 ≤ tau B n^16 := by
  let R := radius B n
  let t := tau B n
  have hp : 0 < t := tau_pos _ _
  have hR : 0 < R := by unfold R; linarith
  have h₀ : (R*t)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hR.le hp.le) (radius_scale B n) 3
  have h₁ : t^13 ≤ 1/64 := (tau_pow B n (show 3 ≤ 13 by decide)).trans
    ((pow_le_pow_left₀ hp.le (tau_small B n) 3).trans (by norm_num))
  calc
    _ = 64*(R*t)^3*t^13*t^16 := by unfold R t; ring
    _ ≤ t^16 := mul_le_of_le_one_left (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right h₀ (pow_nonneg hp.le 13)])

end Witsenhausen.Score

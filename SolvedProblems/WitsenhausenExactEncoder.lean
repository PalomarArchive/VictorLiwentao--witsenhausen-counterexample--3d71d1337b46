module
public import SolvedProblems.WitsenhausenExactSearch

/-! Bisection on the rational pieces, including flat pieces and jump
points. The strict comparison agrees with the layer-set encoder. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

open Grid
variable {B n : ℕ} {p : Pieces}

def bisect (R s : ℚ) (p : Pieces) : ℕ → ℚ
  | 0 => -R
  | k+1 =>
    let a := bisect R s p k
    let m := a + R*(1/2:ℚ)^k
    if p.run m < s then m else a

theorem bisect_bounds {R : ℚ} (hr : 0 ≤ (R:ℝ))
    (hp : MonotoneOn p.read (Icc (-(R:ℝ)) R)) (s : ℚ) (k : ℕ) :
    let a := (bisect R s p k:ℝ)
    let b := a + 2*R*(1/2:ℝ)^k
    let x := encode R p.read s;
    -(R:ℝ) ≤ a ∧ a ≤ x ∧ x ≤ b ∧ b ≤ R := by
  induction k with
  | zero =>
    simp only [bisect,Rat.cast_neg,pow_zero,mul_one]
    obtain ⟨h₁,h₂⟩ := encode_mem hr p.read s
    exact ⟨le_rfl,h₁,by linarith,by linarith⟩
  | succ k ih =>
    obtain ⟨ha,hx,hx',hb⟩ := ih
    let m := bisect R s p k + R*(1/2:ℚ)^k
    have hm : (m:ℝ) = (bisect R s p k:ℝ) + (R:ℝ)*(1/2:ℝ)^k := by simp [m]
    have hz : 0 ≤ (R:ℝ)*(1/2:ℝ)^k := by positivity
    have ht : (m:ℝ) ∈ Icc (-(R:ℝ)) R := ⟨by linarith,by linarith⟩
    rw [bisect]
    by_cases h : p.run m < s
    · rw [ite_eq_left h]
      have he : p.read m < s := by rw [←Pieces.run_eq]; exact_mod_cast h
      refine ⟨ht.1,le_encode hp ht he,?_,?_⟩ <;> rw [pow_succ] <;> unfold m at * <;> linarith
    rw [ite_eq_right h]
    have he : (s:ℝ) ≤ p.read m := by rw [←Pieces.run_eq]; exact_mod_cast le_of_not_gt h
    have h₁ := encode_le hp ht he
    refine ⟨ha,hx,?_,?_⟩ <;> rw [pow_succ] <;> linarith [ht.2]

/-- Midpoint after k steps. The absolute error is at most R / 2^k. -/
def encoderQ (B n : ℕ) (p : Pieces) (s : ℚ) (k : ℕ) : ℚ :=
  bisect (rNat B n) s p k + (rNat B n:ℚ)*(1/2:ℚ)^k

theorem encoderQ_error (ha : Admissible B n p.read) (s : ℚ) (k : ℕ) :
    |(encoderQ B n p s k:ℝ) - encode (radius B n) p.read s| ≤ radius B n*(1/2:ℝ)^k := by
  obtain ⟨_,_,_,_,_,_,_,hp,_⟩ := ha
  have h := bisect_bounds (R := rNat B n) (p := p) (by positivity)
    (by simpa [rNat_eq,window] using hp) s k
  simp only [Rat.cast_natCast,rNat_eq] at h
  unfold encoderQ
  push_cast
  rw [rNat_eq]
  exact abs_le.mpr ⟨by linarith [h.2.2.1],by linarith [h.2.1]⟩

end Witsenhausen.Score.Exact

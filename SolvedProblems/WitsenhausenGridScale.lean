module
public import SolvedProblems.WitsenhausenGrid
public import SolvedProblems.WitsenhausenCostTransfer

/-! The grid and degree from Proposition 3.1, with index n denoting level n+1. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Complex Metric Finset

def rNat (B n : ℕ) := 32*B^2*height B n
def D (B n : ℕ) := 128*(rNat B n)^2
def massBound (B n : ℕ) := (2:ℝ)^(32*(rNat B n)^2)
def mesh (B n : ℕ) := tau B n ^ 256

theorem rNat_eq (B n : ℕ) : (rNat B n : ℝ) = radius B n := by
  simp [rNat,radius]

theorem degree_scale (B n : ℕ) : (D B n : ℝ) * tau B n ≤ 1 := by
  have hb : B ≤ height B n := by unfold height; omega
  have hh : 11 ≤ height B n := by unfold height; omega
  have ht : height B n ≤ 2^height B n := (Nat.lt_two_pow_self).le
  have h : D B n ≤ 2^(height B n ^ 2) := by
    calc
      _ ≤ 128 * (32 * (2^height B n)^2 * (2^height B n))^2 := by
        unfold D rNat
        gcongr; omega
      _ = 2^(7+(5 + height B n*2 + height B n)*2) := by
        rw [pow_add,pow_mul,pow_add,pow_add,pow_mul]
        norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  rw [tau_eq,div_pow,one_pow,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

variable {lam σ : ℝ} {B : ℕ}

theorem rNat_lower (h : ParameterBox lam σ B) (n : ℕ) :
    16*height B n ≤ rNat B n := by
  have ha := (radius_bounds h n).2
  rw [←rNat_eq] at ha
  exact_mod_cast ha

theorem degree_pos (h : ParameterBox lam σ B) (n : ℕ) : 2 ≤ D B n := by
  have hh : 11 ≤ height B n := by unfold height; omega
  unfold D
  nlinarith [rNat_lower h n]

theorem trunc_scale (h : ParameterBox lam σ B) (n : ℕ) :
    massBound B n * (3/4)^D B n ≤ mesh B n := by
  rw [massBound,D,mesh,tau_eq,←pow_mul,pow_mul,pow_mul,←mul_pow]
  have hs : height B n ^ 2 * 256 ≤ rNat B n ^ 2 := by
    nlinarith [Nat.pow_le_pow_left (rNat_lower h n) 2]
  exact (pow_le_pow_left₀ (by positivity)
    (show (2:ℝ)^32 * (3/4)^128 ≤ 1/2 by norm_num) _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs)

theorem error_scale (h : ParameterBox lam σ B) (n : ℕ) :
    (1 + (D B n : ℝ)) * error (D B n) (massBound B n) (mesh B n) ≤ tau B n ^ 120 := by
  let t := tau B n
  let k : ℝ := D B n
  have ht : 0 < t := tau_pos _ _
  have hk : 2 ≤ k := by unfold k; exact_mod_cast degree_pos h n
  have hm := trunc_scale h n
  have hp : 0 ≤ mesh B n := pow_nonneg ht.le _
  have h1 : error (D B n) (massBound B n) (mesh B n) ≤ 7*k*t^256 := by
    change _ ≤ 7*k*mesh B n
    unfold error
    change 4 * _ * _ + k * _ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hk hp]
  have h2 : (k*t)^2 ≤ 1 := by
    have hb : 0 ≤ k*t := mul_nonneg (by linarith) ht.le
    simpa using pow_le_pow_left₀ hb (degree_scale B n) 2
  have h3 : t^134 ≤ 1/16 := (tau_pow B n (show 2 ≤ 134 by decide)).trans
    ((pow_le_pow_left₀ ht.le (tau_small B n) 2).trans (by norm_num))
  have h4 : 14*(k*t)^2*t^134 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (pow_nonneg ht.le 134)]
  calc
    _ ≤ (2*k)*(7*k*t^256) := by
      apply mul_le_mul (show 1+k ≤ 2*k by linarith) h1 _ (by linarith)
      unfold error massBound mesh
      positivity
    _ = (14*(k*t)^2*t^134)*t^120 := by ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg ht.le _) h4

end Witsenhausen.Grid

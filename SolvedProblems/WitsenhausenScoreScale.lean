module
public import SolvedProblems.WitsenhausenFourMoments
public import SolvedProblems.WitsenhausenIntegrated
public import SolvedProblems.WitsenhausenCatalogue

/-! The absolute precision required by the small-denominator estimate,
with the actual parameters of the word and the scoring window. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid

def width (B n : ℕ) := 16*(32*B^4)*rNat B n + kernelRadius B n + 2

theorem width_eq (B n : ℕ) :
    (width B n : ℝ) = K B n + (kernelRadius B n : ℝ) + 2 := by
  simp [width,K,rNat_eq]

theorem width_pos (B n : ℕ) : 1 ≤ width B n := by unfold width; omega

theorem eps_scale (B n : ℕ) : budget (width B n) ≤
    (1/2:ℝ)^(kernelRadius B n^2)*tau B n^60 := by
  let W := width B n
  have hk : kernelRadius B n ≤ W := by unfold W width; omega
  have hh : height B n ≤ W := by
    apply le_trans _ hk
    unfold kernelRadius
    omega
  have hw : 1 ≤ W := width_pos _ _
  have he : 7+W*5+(kernelRadius B n^2+height B n^2*60) ≤ ell W := by
    unfold ell
    nlinarith [Nat.pow_le_pow_left hk 2,Nat.pow_le_pow_left hh 2]
  have hc : 100*(W:ℝ)^5 ≤ (2:ℝ)^(7+W*5) := by
    have h : 100*W^5 ≤ (2:ℕ)^(7+W*5) := by
      rw [pow_add,pow_mul]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5)
    exact_mod_cast h
  rw [budget,rho,tau_eq,←pow_mul,←pow_add,div_pow,one_pow,div_pow,one_pow,←mul_div_assoc,
    mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) he

theorem budget_small (B n : ℕ) : budget (width B n) ≤ tau B n^60 :=
  (eps_scale B n).trans (mul_le_of_le_one_left (pow_nonneg (tau_pos _ _).le _)
    (pow_le_one₀ (by norm_num) (by norm_num)))

theorem rho_small (B n : ℕ) : rho (width B n) ≤ tau B n^60 := by
  apply le_trans _ (budget_small B n)
  have hw : (1:ℝ) ≤ width B n := by exact_mod_cast width_pos B n
  exact le_mul_of_one_le_left (rho_pos _).le
    (show (1:ℝ) ≤ 100*(width B n:ℝ)^5 by linarith [one_le_pow₀ (n := 5) hw])

variable {B n : ℕ} {c : ℝ} {a : ℝ → ℝ}

theorem full_window (ha : Admissible B n a) (hc : |c-constant| ≤ rho (width B n)) :
    Window (width B n) (radius B n) c a := by
  obtain ⟨_,_,_,_,_,_,_,hm,ht⟩ := ha
  have hr : 0 ≤ radius B n := by unfold radius; positivity
  have hk : 0 ≤ K B n := by unfold K; positivity
  have hz : 0 ≤ scoreRadius B n := by unfold scoreRadius; positivity
  refine ⟨width_pos _ _,hr,?_,hm,fun t hh => (ht t hh).1.trans ?_,hc⟩
  all_goals rw [width_eq,←kernelRadius_eq]; linarith

theorem in_window {z : ℝ} (hz : |z| ≤ scoreRadius B n) :
    |z| + radius B n ≤ (width B n:ℝ) := by
  rw [width_eq,←kernelRadius_eq]
  have hk : 0 ≤ K B n := by unfold K radius; positivity
  linarith

def massPoly (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) := pZero (width B n) (radius B n) c a
def firstPoly (B n : ℕ) (c : ℝ) (a : ℝ → ℝ) := pOne (width B n) (radius B n) c a

theorem computed_quotient {lam σ : ℝ} (h : ParameterBox lam σ B) (ha : Admissible B n a)
    (hc : |c-constant| ≤ rho (width B n)) (Q : ℝ → ℝ) (hq : Measurable Q)
    (hout : ∀ z, scoreRadius B n < |z| → Q z = 0)
    (hcell : ∀ z, |z| ≤ scoreRadius B n → ∃ x : ℝ, |x| ≤ scoreRadius B n ∧
      |z-x| ≤ 1/(10*(scoreRadius B n + radius B n)) ∧
      Q z = geometric (massPoly B n c a z) (firstPoly B n c a z)
        (massPoly B n c a x) (32*height B n^2)) :
    Integrable Q ∧
    |constant * (∫ z, Q z) - constant * (∫ z, posteriorTerm (encode (radius B n) a) z)|
      ≤ tau B n^55 := by
  apply integrated_quotient h n a Q hq hout
  have hw := full_window ha hc
  intro z hz
  obtain ⟨x,hx,he,hg⟩ := hcell z hz
  exact ⟨x,_,_,_,hx,he,(hw.pZero_error (in_window hz)).trans (eps_scale B n),
    (hw.pOne_error (in_window hz)).trans (eps_scale B n),
    (hw.pZero_error (in_window hx)).trans (eps_scale B n),hg⟩

end Witsenhausen.Score

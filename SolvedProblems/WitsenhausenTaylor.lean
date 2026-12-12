module
public import SolvedProblems.WitsenhausenCauchy
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Taylor truncation and coefficient rounding on a disk just large enough
to control the first derivative on the real window. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Complex Metric Finset

def coeff (F : ℂ → ℂ) (j : ℕ) : ℂ :=
  (↑j.factorial : ℂ)⁻¹ * iteratedDeriv j F 0

def poly (k : ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ j ∈ range k, a j * z^j

variable {F : ℂ → ℂ} {M : ℝ} (hd : Differentiable ℂ F)
    (hb : ∀ z ∈ sphere (0:ℂ) 2, ‖F z‖ ≤ M)

include hd hb in
theorem coeff_bound (j : ℕ) : ‖coeff F j‖ ≤ M / 2^j := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    j (by norm_num : (0:ℝ) < 2) hd.diffContOnCl hb
  have hp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [coeff,norm_mul,norm_inv,norm_natCast,inv_mul_le_iff₀ hp,← mul_div_assoc]
  exact h

include hd hb in
theorem tail (hm : 0 ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 3/2) :
    ‖F z - poly k (coeff F) z‖ ≤ 4*M*(3/4)^k := by
  have ht : HasSum (fun j => coeff F j * z^j) (F z) := by
    convert hasSum_taylorSeries_of_entire hd 0 z using 1
    funext j
    simp only [coeff,smul_eq_mul,sub_zero]
    ring
  have hs : HasSum (fun j => coeff F (j+k) * z^(j+k)) (F z - poly k (coeff F) z) := by
    apply (hasSum_nat_add_iff (f := fun j => coeff F j * z^j) k).mpr
    rwa [poly,sub_add_cancel]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3:ℝ)/4 < 1)).mul_left (M*(3/4)^k)
  rw [show 4*M*(3/4)^k = M*(3/4)^k*(1-3/4)⁻¹ by ring]
  apply hs.norm_le_of_bounded hg
  intro j
  rw [norm_mul,norm_pow]
  calc
    _ ≤ M/2^(j+k)*(3/2)^(j+k) := by gcongr; exact coeff_bound hd hb _
    _ = M * (3/4)^(j+k) := by rw [div_mul_eq_mul_div, mul_div_assoc, ←div_pow]; norm_num
    _ = _ := by rw [add_comm,pow_add,mul_assoc]

theorem near_power {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) {z : ℂ}
    (hz : ‖z‖ ≤ 1 + (k:ℝ)⁻¹) : ‖z‖^j ≤ 3 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ (1 + (k:ℝ)⁻¹)^j := by gcongr
    _ ≤ (1 + (k:ℝ)⁻¹)^k := pow_le_pow_right₀ (by simp) hj
    _ ≤ (Real.exp (k:ℝ)⁻¹)^k := by
      gcongr
      linarith [Real.add_one_le_exp (k:ℝ)⁻¹]
    _ ≤ 3 := by rw [←Real.exp_nat_mul,mul_inv_cancel₀ hp.ne']; exact Real.exp_one_lt_three.le

def rounded (δ : ℝ) (z : ℂ) : ℂ := z + (↑(δ * ⌊z.re/δ⌋ - z.re) : ℂ)

theorem grid_error {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ‖z - rounded δ z‖ ≤ δ := by
  have hl := (le_div_iff₀' hδ).mp (Int.floor_le (z.re/δ))
  have hu := (div_lt_iff₀' hδ).mp (Int.lt_floor_add_one (z.re/δ))
  simp only [rounded,sub_add_cancel_left,norm_neg,norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem rounding {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) (a : ℕ → ℂ)
    {z : ℂ} (hz : ‖z‖ ≤ 1 + (k:ℝ)⁻¹) :
    ‖poly k a z - poly k (rounded δ ∘ a) z‖ ≤ k * (δ*3) := by
  rw [poly,poly,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range k, δ*3 := by
      apply sum_le_sum
      intro j hj
      rw [Function.comp_apply,← sub_mul,norm_mul,norm_pow]
      exact mul_le_mul (grid_error hδ _) (near_power hk (mem_range.mp hj).le hz)
        (by positivity) hδ.le
    _ = _ := by simp

end Witsenhausen.Grid

module
public import SolvedProblems.WitsenhausenKernelSeries

/-! Approximating the normal density and distribution with the same
truncation and a rounded normalization constant. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

theorem cdf_half : cdf 0 = 1/2 := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have hs : normal.map (fun x => -x) = normal := by
    rw [normal,gaussianReal_map_neg,neg_zero]
  have he : normal (Iic 0) = normal (Iic 0)ᶜ := by
    conv_lhs => rw [←hs,Measure.map_apply (by fun_prop) measurableSet_Iic]
    apply measure_congr
    have hn : ∀ᵐ x ∂normal, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    simp only [mem_preimage,mem_Iic,mem_compl_iff,neg_nonpos,not_le]
    exact propext ⟨fun h => lt_of_le_of_ne h hx.symm,le_of_lt⟩
  have hh : normal.real (Iic 0) = normal.real (Iic 0)ᶜ := congrArg ENNReal.toReal he
  rw [measureReal_compl measurableSet_Iic,probReal_univ] at hh
  unfold cdf
  linarith

theorem cdf_integral (x : ℝ) : cdf x = 1/2 + ∫ t in (0:ℝ)..x, density t := by
  have hi (a b : ℝ) (h : a ≤ b) : cdf b - cdf a = ∫ t in a..b, density t := by
    rw [cdf_change h,intervalIntegral.integral_of_le h,Measure.real,normal,
      gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun z => gaussianPDFReal_nonneg _ _ _)]
    simp_rw [density_eq]
  rcases le_total 0 x with h|h
  · rw [←hi 0 x h,cdf_half,add_sub_cancel]
  rw [intervalIntegral.integral_symm,←hi x 0 h,cdf_half]
  ring

def phi (W : ℕ) (c t : ℝ) := c*series W t
def Phi (W : ℕ) (c x : ℝ) := 1/2 + ∫ t in (0:ℝ)..x, phi W c t

theorem cont_phi (W : ℕ) (c : ℝ) : Continuous (phi W c) :=
  continuous_const.mul (series_diff W).continuous

theorem cont_Phi (W : ℕ) (c : ℝ) : Continuous (Phi W c) :=
  continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => (cont_phi W c).intervalIntegrable _ _) _)

theorem cont_density : Continuous density := by unfold density; fun_prop

theorem cont_cdf : Continuous cdf := by
  rw [show cdf = _ from funext cdf_integral]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => cont_density.intervalIntegrable _ _) _)

theorem constant_le : constant ≤ 1 := inv_le_one_of_one_le₀
  ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three]))

variable {W : ℕ} {c x : ℝ}

theorem rho_pos (W : ℕ) : 0 < rho W := by unfold rho; positivity
theorem rho_le (W : ℕ) : rho W ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem phi_bound (hW : 1 ≤ W) (hc : |c - constant| ≤ rho W) (hx : |x| ≤ W) :
    |phi W c x - density x| ≤ 3*rho W := by
  have hc' : |c| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [constant_pos,constant_le,rho_le W,abs_le.mp hc]
  let E := Real.exp (-x^2/2)
  have he : |E| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have e : phi W c x - density x = c*(series W x - E) + (c-constant)*E := by
    unfold phi density E
    rw [show -(1/2:ℝ)*x^2 = -x^2/2 by ring]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hp := rho_pos W
  have hb := (series_error W hW x hx).1
  exact (add_le_add (mul_le_mul hc' hb (abs_nonneg _) (by norm_num))
    (mul_le_mul hc he (abs_nonneg _) hp.le)).trans (by linarith)

theorem Phi_bound (hW : 1 ≤ W) (hc : |c - constant| ≤ rho W) (hx : |x| ≤ W) :
    |Phi W c x - cdf x| ≤ 3*rho W*W := by
  rw [Phi,cdf_integral,add_sub_add_left_eq_sub,
    ←intervalIntegral.integral_sub ((cont_phi W c).intervalIntegrable _ _)
      (cont_density.intervalIntegrable _ _),←Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3*rho W) ?_)
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hx (by have := rho_pos W; positivity)
  intro y hy
  rw [Real.norm_eq_abs]
  apply phi_bound hW hc
  rw [abs_le]
  rw [mem_uIoc] at hy
  rcases hy with hy|hy <;> constructor <;> linarith [hy.1,hy.2,abs_le.mp hx,Nat.cast_nonneg (α := ℝ) W]

end Witsenhausen.Score

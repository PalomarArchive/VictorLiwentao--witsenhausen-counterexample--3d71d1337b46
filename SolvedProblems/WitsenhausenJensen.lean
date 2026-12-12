module
public import SolvedProblems.WitsenhausenCauchy
public import Mathlib.Analysis.Complex.JensenFormula

/-! Counting real curvature zeros by applying Jensen's inequality to the
entire second derivative on concentric disks. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set MeasureTheory Metric MeromorphicOn

/-- A real zero of the restriction contributes at least one to the
complex divisor. Nonvanishing at the center rules out infinite order. -/
theorem count_real_zeros {F : ℂ → ℂ} {H : ℝ → ℝ} (hd : Differentiable ℂ F)
    (he : ∀ x : ℝ, F x = H x) {R t : ℝ} (ht : t ∈ Icc (-R) R) (hn : F t ≠ 0) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ x ∈ Icc (-R) R ∧ H x = 0) ∧
      (S.card : ℤ) ≤ ∑ᶠ z, divisor F (closedBall (t:ℂ) (2*R)) z := by
  classical
  let U := closedBall (t:ℂ) (2*R)
  let D := divisor F U
  have ha : AnalyticOnNhd ℂ F univ := fun z _ => hd.analyticAt z
  have hu : AnalyticOnNhd ℂ F U := ha.mono (subset_univ _)
  have hf : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  let Z := {x : ℝ | x ∈ Icc (-R) R ∧ H x = 0}
  have sub : Z ⊆ Complex.ofReal ⁻¹' Function.support D := by
    rintro x ⟨hx,hx'⟩
    have hxU : (x:ℂ) ∈ U := by
      rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
    have htop := ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ (t:ℂ)) (mem_univ (x:ℂ)) (by
        rw [((hd.analyticAt _).analyticOrderAt_eq_zero.mpr hn)]
        simp)
    obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp htop
    have hne : m ≠ 0 := by
      intro h
      have h0 := (hd.analyticAt (x:ℂ)).analyticOrderAt_eq_zero.mp
        (by rw [←hm,h]; rfl)
      simp [he,hx'] at h0
    change divisor F U (x:ℂ) ≠ 0
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hu hxU,←hm]
    simp [hne]
  have hZ := (hf.preimage Complex.ofReal_injective.injOn).subset sub
  refine ⟨hZ.toFinset, fun x => hZ.mem_toFinset, ?_⟩
  have hsub : hZ.toFinset.image Complex.ofReal ⊆ hf.toFinset := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hf.mem_toFinset.mpr (sub (hZ.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Complex.ofReal_injective] at hcard
  apply le_trans (Int.ofNat_le.mpr hcard)
  change _ ≤ ∑ᶠ z, D z
  rw [finsum_eq_sum_of_support_subset _ (show Function.support D ⊆ ↑hf.toFinset by simp)]
  calc
    _ = ∑ _z ∈ hf.toFinset, (1:ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      have hne : D z ≠ 0 := hf.mem_toFinset.mp hz
      have hnn : 0 ≤ D z := hu.divisor_nonneg z
      omega

variable {lam σ B R : ℝ} {f g : ℝ → ℝ}

theorem jensen_arithmetic (h : ParameterBox lam σ B) (hR : 32*B^2 ≤ R)
    {a : ℝ} (ha : 1/(2*σ) ≤ a) :
    Real.log (Real.exp (32*R^2) / a) / Real.log (4*R / (2*R)) ≤
      64*R^2 + Real.log (2*B)/Real.log 2 ∧
    64*R^2 + Real.log (2*B)/Real.log 2 ≤ 65*R^2 := by
  have hb := h.pos
  have hs := h.sigma
  obtain ⟨h64,hbr⟩ := radius_large h hR
  have hr : 0 < R := by linarith
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have h2 : 1/2 ≤ Real.log 2 := by
    have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at hx
    linarith
  have hp : 0 < Real.log 2 := by linarith
  have hn : -Real.log a ≤ Real.log (2*B) := by
    rw [←Real.log_inv]
    apply Real.log_le_log (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left h.sigma_hi (by norm_num : (0:ℝ) ≤ 2))
    rw [inv_le_iff_one_le_mul₀ ha']
    rw [div_le_iff₀ (by positivity)] at ha
    linarith
  rw [show 4*R/(2*R) = 2 by field_simp; ring,
    Real.log_div (Real.exp_pos _).ne' ha'.ne',Real.log_exp]
  constructor
  · rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg R)]
  · have hx : Real.log (2*B)/Real.log 2 ≤ R^2 := by
      rw [div_le_iff₀ hp]
      nlinarith [Real.log_le_sub_one_of_pos (show 0 < 2*B by positivity),
        mul_le_mul_of_nonneg_left h2 (sq_nonneg R)]
    linarith

theorem curvature_zeros (h : ParameterBox lam σ B) (hf : Measurable f)
    (opt : cost lam σ f g = value lam σ) (hR : 32*B^2 ≤ R) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ x ∈ Icc (-R) R ∧
        deriv (deriv (normalized lam σ (bayes f))) x = 0) ∧
      (S.card : ℝ) ≤ 64*R^2 + Real.log (2*B)/Real.log 2 ∧
      (S.card : ℝ) ≤ 65*R^2 := by
  let F := deriv (deriv (entireLoss lam σ (bayes f)))
  have hd : Differentiable ℂ F := (entireLoss_differentiable _ _ (measurable_bayes hf)
    (noise_finite h.lam_pos h.sigma hf opt)).deriv.deriv
  obtain ⟨t,ht,hl⟩ := curvature_center h hf opt hR
  have he := (normalized_smooth h.lam_pos h.sigma hf opt).2.2
  have hs := h.sigma
  have ha : 1/(2*σ) ≤ ‖F t‖ := by
    unfold F
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hl.trans (le_abs_self _)
  have hn : F t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ha)
  obtain ⟨S,hS,hc⟩ := count_real_zeros hd he ht hn
  have hr : 0 < R := by linarith [(radius_large h hR).1]
  have ho : |4*R| = 4*R := abs_of_pos (by positivity)
  have hi : |2*R| = 2*R := abs_of_pos (by positivity)
  have hj := AnalyticOnNhd.sum_divisor_le (f := F) (c := (t:ℂ)) (r := 2*R) (R := 4*R)
    (by rw [hi]; positivity) (by rw [hi,ho]; linarith)
    (Real.one_le_exp (by positivity : (0:ℝ) ≤ 32*R^2)) (fun z _ => hd.analyticAt z) hn
    (fun z hz => curvature_upper h hf opt hR ht (by rw [ho,mem_sphere] at hz; exact hz.le))
  rw [hi] at hj
  obtain ⟨h₁,h₂⟩ := jensen_arithmetic h hR ha
  have hc' : (S.card : ℝ) ≤ 64*R^2 + Real.log (2*B)/Real.log 2 := by
    apply le_trans _ (hj.trans h₁)
    exact_mod_cast hc
  exact ⟨S,hS,hc',hc'.trans h₂⟩

end Witsenhausen

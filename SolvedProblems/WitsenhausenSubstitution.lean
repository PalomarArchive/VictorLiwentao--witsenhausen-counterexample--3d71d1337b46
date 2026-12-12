module
public import SolvedProblems.WitsenhausenDensitySeries

/-! Uniform perturbation of the layer integral. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

variable {R c : ℝ} {W : ℕ} {a : ℝ → ℝ}

structure Window (W : ℕ) (R c : ℝ) (a : ℝ → ℝ) : Prop where
  large : 1 ≤ W
  pos : 0 ≤ R
  width : R ≤ W
  mono : MonotoneOn a (Icc (-R) R)
  size : ∀ t ∈ Icc (-R) R, |a t| ≤ W
  norm : |c-constant| ≤ rho W

def budget (W : ℕ) := 100*(W:ℝ)^5*rho W

def substitute (W : ℕ) (R c : ℝ) (a : ℝ → ℝ) (u w : ℝ → ℝ) :=
  u (-R) + ∫ t in Icc (-R) R, w t * (1 - Phi W c (a t))

variable (h : Window W R c a)
include h

theorem Window.int {G : ℝ × ℝ → ℝ} (hg : Continuous G) :
    IntegrableOn (fun t => G (t,a t)) (Icc (-R) R) := by
  obtain ⟨b,hb,he,_⟩ := window_extension h.pos h.mono
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (-R) R ×ˢ Icc (-(W:ℝ)) W))
  have hi : IntegrableOn (fun t => G (t,b t)) (Icc (-R) R) := by
    apply Integrable.of_bound (hg.measurable.comp (measurable_id.prodMk hb.measurable)).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC _ ⟨ht,by dsimp only; rw [he ht]; exact abs_le.mp (h.size t ht)⟩
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [he ht]

theorem Window.change {G H : ℝ × ℝ → ℝ} (hg : Continuous G) (hh : Continuous H)
    {b : ℝ} (hb : ∀ t ∈ Icc (-R) R, |G (t,a t) - H (t,a t)| ≤ b) :
    |(∫ t in Icc (-R) R, G (t,a t)) - ∫ t in Icc (-R) R, H (t,a t)| ≤ b*(2*R) := by
  rw [←integral_sub (h.int hg) (h.int hh),←Real.norm_eq_abs]
  have he : volume.real (Icc (-R) R) = 2*R := by
    rw [Real.volume_real_Icc,max_eq_left (by linarith [h.pos])]
    ring
  conv_rhs => rw [←he]
  exact norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; finiteness)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht)

theorem Window.avg_int {u : ℝ → ℝ} (hu : Continuous u) :
    Integrable (fun s => u (encode R a s)) normal := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn (s := Icc (-R) R))
  exact Integrable.of_bound (hu.measurable.comp (encode_mono R a).measurable).aestronglyMeasurable
    C (ae_of_all _ fun s => hC _ (encode_mem h.pos _ s))

theorem Window.estimate {u w v : ℝ → ℝ} (hd : ∀ t, HasDerivAt u (w t) t) (hw : Continuous w)
    (hv : Continuous v) (hb : ∀ t ∈ Icc (-R) R, |w t| ≤ 4*(W:ℝ)^2)
    (he : ∀ t ∈ Icc (-R) R, |u t - v t| ≤ W*rho W) :
    |substitute W R c a u w - ∫ s, v (encode R a s) ∂normal| ≤ budget W := by
  have hp := rho_pos W
  have hl : (1:ℝ) ≤ W := by exact_mod_cast h.large
  have h1 : |substitute W R c a u w - ∫ s, u (encode R a s) ∂normal| ≤
      4*(W:ℝ)^2*(3*rho W*W)*(2*R) := by
    rw [substitute,layer_moment h.pos h.mono hd hw,add_sub_add_left_eq_sub]
    apply h.change (G := fun x => w x.1*(1-Phi W c x.2))
      (H := fun x => w x.1*(1-cdf x.2))
      ((hw.comp continuous_fst).mul (continuous_const.sub ((cont_Phi W c).comp continuous_snd)))
      ((hw.comp continuous_fst).mul (continuous_const.sub (cont_cdf.comp continuous_snd)))
    intro t ht
    dsimp only
    rw [←mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm (cdf _)]
    exact mul_le_mul (hb t ht) (Phi_bound h.large h.norm (h.size t ht))
      (abs_nonneg _) (by positivity)
  have hu : Continuous u := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have h2 : |(∫ s, u (encode R a s) ∂normal) - ∫ s, v (encode R a s) ∂normal| ≤ W*rho W := by
    rw [←integral_sub (h.avg_int hu) (h.avg_int hv),←Real.norm_eq_abs]
    apply le_trans (norm_integral_le_of_norm_le_const (C := W*rho W) ?_)
    · rw [probReal_univ,mul_one]
    exact ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact he _ (encode_mem h.pos _ _)
  apply (abs_sub_le _ _ _).trans (le_trans (add_le_add h1 h2) ?_)
  have h3 : 4*(W:ℝ)^2*(3*rho W*W)*(2*R) ≤ 24*(W:ℝ)^4*rho W := by
    apply le_trans (b := 4*(W:ℝ)^2*(3*rho W*W)*(2*W))
    · gcongr; exact h.width
    exact le_of_eq (by ring)
  unfold budget
  apply le_trans (add_le_add_left h3 _)
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have h4 := pow_le_pow_right₀ hl (by decide : 4 ≤ (5:ℕ))
  have h5 := pow_le_pow_right₀ hl (by decide : 1 ≤ (5:ℕ))
  rw [pow_one] at h5
  linarith

end Witsenhausen.Score

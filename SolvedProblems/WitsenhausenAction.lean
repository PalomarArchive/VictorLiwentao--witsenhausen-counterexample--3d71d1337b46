module
public import SolvedProblems.WitsenhausenFinite

/-! Existence, first step. Against a Borel decoder the action loss may
be infinite, but it is lower semicontinuous. Minimizing separately for
each input gives a monotone Borel response by the strict crossing inequality. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Filter Topology MeasureTheory Set
open scoped ENNReal

def noiseLoss (g : ℝ → ℝ) (y : ℝ) :=
  ∫⁻ n, ENNReal.ofReal ((y - g (y+n))^2) ∂normal

def action (lam σ : ℝ) (g : ℝ → ℝ) (s y : ℝ) :=
  ENNReal.ofReal (lam*(y-σ*s)^2) + noiseLoss g y

variable {lam σ : ℝ} {g f : ℝ → ℝ}

theorem action_cost (hl : 0 < lam) (σ : ℝ) (hf : Measurable f) (g : ℝ → ℝ) :
    cost lam σ f g = ∫⁻ s, action lam σ g s (f s) ∂normal := by
  unfold action cost estimation noiseLoss
  simp_rw [ENNReal.ofReal_mul hl.le]
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop)]

attribute [local fun_prop] ENNReal.continuous_ofReal

theorem noise_lsc (hg : Measurable g) : LowerSemicontinuous (noiseLoss g) := by
  let d := fun y z => ENNReal.ofReal (constant * ((y - g z)^2 * kernel z y))
  have he : noiseLoss g = fun y => ∫⁻ z, d y z := funext (translated_loss hg)
  rw [he,lowerSemicontinuous_iff_le_liminf]
  intro x
  refine le_trans (lintegral_mono ?_) (lintegral_liminf_le (f := d)
    (fun y => by unfold d kernel; fun_prop))
  intro z
  have hc : Continuous (fun y => d y z) := by unfold d kernel; fun_prop
  exact (hc.tendsto x).liminf_eq.ge

theorem action_lsc (lam σ : ℝ) (hg : Measurable g) (s : ℝ) :
    LowerSemicontinuous (action lam σ g s) :=
  (show Continuous (fun y => ENNReal.ofReal (lam*(y-σ*s)^2)) by fun_prop).lowerSemicontinuous.add
    (noise_lsc hg)

theorem action_bound (hl : 0 < lam) {s y : ℝ} {v : ℝ≥0∞}
    (hv : v ≠ ⊤) (hy : action lam σ g s y ≤ v) :
    |y| ≤ Real.sqrt (v.toReal/lam) + |σ*s| := by
  have h : ENNReal.ofReal (lam*(y-σ*s)^2) ≤ v := le_trans le_self_add hy
  have hh := (ENNReal.ofReal_le_iff_le_toReal hv).mp h
  have he : |y-σ*s| ≤ Real.sqrt (v.toReal/lam) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hl).mpr (by linarith))
  linarith [abs_sub_abs_le_abs_sub y (σ*s)]

def Response (lam σ : ℝ) (g f : ℝ → ℝ) : Prop :=
  ∀ s, (action lam σ g s (f s) ≠ ⊤) ∧ ∀ y, action lam σ g s (f s) ≤ action lam σ g s y

theorem response_exists (hl : 0 < lam) (hg : Measurable g)
    (hc : cost lam σ f g ≠ ⊤) : ∃ F, Response lam σ g F := by
  have hn : ∃ t, noiseLoss g t ≠ ⊤ := by
    by_contra! h
    apply hc
    change _ + (∫⁻ s, noiseLoss g (f s) ∂normal) = ⊤
    simp [h]
  obtain ⟨t,ht⟩ := hn
  suffices ∀ s, ∃ x, action lam σ g s x ≠ ⊤ ∧ ∀ y, action lam σ g s x ≤ action lam σ g s y by
    choose F hF using this
    exact ⟨F,hF⟩
  intro s
  let v := action lam σ g s t
  have hv : v ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ht⟩
  let r := Real.sqrt (v.toReal/lam) + |σ*s|
  have hmem : t ∈ Icc (-r) r := abs_le.mp (action_bound hl hv (le_refl (action lam σ g s t)))
  obtain ⟨x,_,hx⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨t,hmem⟩ isCompact_Icc
    ((action_lsc lam σ hg s).lowerSemicontinuousOn _)
  refine ⟨x,ne_top_of_le_ne_top hv (hx hmem),fun y => ?_⟩
  rcases le_total (action lam σ g s y) v with h|h
  · exact hx (abs_le.mp (action_bound hl hv h))
  · exact (hx hmem).trans h

theorem Response.mono (h : Response lam σ g f) (hl : 0 < lam) (hs : 0 < σ) :
    Monotone f := by
  intro s t hst
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  by_contra! hne
  have hn (x : ℝ) : noiseLoss g (f x) ≠ ⊤ := (ENNReal.add_ne_top.mp (h x).1).2
  have he (x y : ℝ) :
      (action lam σ g x (f y)).toReal = lam*(f y-σ*x)^2 + (noiseLoss g (f y)).toReal := by
    rw [action,ENNReal.toReal_add ENNReal.ofReal_ne_top (hn y),
      ENNReal.toReal_ofReal (by positivity)]
  have hu (x y : ℝ) := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hn y⟩) ((h x).2 (f y))
  have h₁ := hu s t
  have h₂ := hu t s
  change (action lam σ g s (f s)).toReal ≤ (action lam σ g s (f t)).toReal at h₁
  change (action lam σ g t (f t)).toReal ≤ (action lam σ g t (f s)).toReal at h₂
  rw [he,he] at h₁ h₂
  linarith [mul_pos (mul_pos hl hs) (mul_pos (sub_pos.mpr hst) (sub_pos.mpr hne))]

theorem Response.improves {F : ℝ → ℝ} (h : Response lam σ g F)
    (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f) :
    cost lam σ F g ≤ cost lam σ f g := by
  rw [action_cost hl _ (h.mono hl hs).measurable,action_cost hl _ hf]
  exact lintegral_mono fun s => (h s).2 (f s)

end Witsenhausen

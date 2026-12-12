module
public import SolvedProblems.WitsenhausenMinorant

/-! Section 2, Lemma 2.1 of the inverse threshold paper. The function
H uses the posterior version of the decoder throughout, as in the paper. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Set Filter Topology
open scoped ENNReal

def normalized (lam σ : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  (lam*t^2+(noiseLoss g t).toReal)/(2*lam*σ)

variable {lam σ : ℝ} {f g : ℝ → ℝ}

theorem normalized_eq (lam σ : ℝ) (hg : Measurable g) (t : ℝ) :
    normalized lam σ g t = (lam*t^2 + ∫ z, densityLoss g t z)/(2*lam*σ) := by
  rw [normalized,noiseLoss,translated_loss hg,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z => show 0 ≤ densityLoss g t z from
        mul_nonneg constant_pos.le (mul_nonneg (sq_nonneg _) (kernel_pos _ _).le))
      (by unfold densityLoss kernel; fun_prop)]
  rfl

theorem normalized_deriv (lam σ : ℝ) (hg : Measurable g) (hn : ∀ t, noiseLoss g t ≠ ⊤)
    (t : ℝ) : HasDerivAt (normalized lam σ g) (leftInverse lam σ g t) t := by
  have hd : HasDerivAt (fun x => lam*x^2) (2*lam*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul lam) using 1
    ring
  exact (hd.add (noise_deriv hg hn t)).div_const (2*lam*σ)

theorem Response.tilts (h : Response lam σ g f) (hl : 0 < lam) (hs : 0 < σ)
    (hg : Measurable g) (hn : ∀ t, noiseLoss g t ≠ ⊤) :
    Tilts (normalized lam σ g) f := by
  refine ⟨(h.mono hl hs).strictMono_of_injective (h.left_inverse hl hs hg hn).injective,
    h.unbounded hl hs hn, ?_⟩
  intro s t
  have he (x : ℝ) : (action lam σ g s x).toReal =
      lam*(x-σ*s)^2 + (noiseLoss g x).toReal := by
    rw [action,ENNReal.toReal_add ENNReal.ofReal_ne_top (hn _),ENNReal.toReal_ofReal (by positivity)]
  have hu := ENNReal.toReal_mono
    (show action lam σ g s t ≠ ⊤ from ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hn _⟩)
    ((h s).2 t)
  rw [he,he] at hu
  unfold normalized
  rw [div_add' _ _ _ (by positivity),div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- The full inverse threshold lemma. The last clause states constancy
on any interval of strict separation, including its finite endpoints. -/
theorem inverse_threshold (hl : 0 < lam) (hs : 0 < σ) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) :
    let H := normalized lam σ (bayes f)
    ∃ F b : ℝ → ℝ, IsGreatest {G | ConvexOn ℝ univ G ∧ G ≤ H} F ∧
      (∀ t, HasDerivAt F (b t) t) ∧ Continuous b ∧ Monotone b ∧
      f =ᵐ[normal] inverse b ∧ (∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) ∧
      (∀ t, F t = H t → HasDerivAt H (b t) t) ∧
      (∀ x y, x ≤ y → (∀ t ∈ Ioo x y, F t < H t) → b x = b y) := by
  intro H
  obtain ⟨r,he,hr⟩ := optimal_response hl hs hf opt hg
  have hn := noise_finite hl hs hf opt
  have h := hr.tilts hl hs (measurable_bayes hf) hn
  obtain ⟨hm,hi,hb⟩ := threshold_spec h.strict.monotone h.unbounded
  refine ⟨minorant H r,threshold r,h.greatest,h.derivative,h.continuous,hm,he.trans hi,
    ?_,?_,h.gap⟩
  · intro t
    apply measure_congr
    apply EventuallyEq.trans _ (hb t)
    filter_upwards [he] with s hx
    simp [hx]
  · intro t ht
    have hd := normalized_deriv lam σ (measurable_bayes hf) hn t
    have hmin : IsLocalMin (H - minorant H r) t := by
      refine Eventually.of_forall fun y => ?_
      change H t - minorant H r t ≤ H y - minorant H r y
      rw [ht,sub_self]
      exact sub_nonneg.mpr (h.below y)
    have eq := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd.sub (h.derivative t)))
    exact eq ▸ hd
end Witsenhausen

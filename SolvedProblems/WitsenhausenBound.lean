module
public import SolvedProblems.WitsenhausenAction

/-! Averaging the optimal action inequality over a fresh Gaussian input
bounds each response at every input, uniformly across a cost sublevel. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

def allowance (lam σ s : ℝ) (v : ℝ≥0∞) :=
  v + v + ∫⁻ x, ENNReal.ofReal ((2*lam)*(σ*x-σ*s)^2) ∂normal

theorem allowance_finite (lam σ s : ℝ) {v : ℝ≥0∞} (hv : v ≠ ⊤) :
    allowance lam σ s v ≠ ⊤ := by
  have h : MemLp (fun x => σ*x) 2 normal :=
    (memLp_id_gaussianReal' 2 (by norm_num)).const_mul σ
  have hd := ((h.sub (memLp_const (σ*s))).integrable_sq.const_mul (2*lam)).lintegral_lt_top.ne
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hv,hv⟩,hd⟩

theorem compare_action {lam : ℝ} (hl : 0 < lam) (σ : ℝ) (g : ℝ → ℝ) (s x y : ℝ) :
    action lam σ g s y ≤ action lam σ g x y + action lam σ g x y +
      ENNReal.ofReal ((2*lam)*(σ*x-σ*s)^2) := by
  have he : lam*(y-σ*s)^2 ≤ lam*(y-σ*x)^2 + lam*(y-σ*x)^2 + (2*lam)*(σ*x-σ*s)^2 := by
    linarith [mul_nonneg hl.le (sq_nonneg (y-2*σ*x+σ*s))]
  have hu := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)] at hu
  unfold action
  have hn : noiseLoss g y ≤ noiseLoss g y + noiseLoss g y := le_self_add
  exact (add_le_add hu hn).trans_eq (by ac_rfl)

theorem Response.bound {lam σ : ℝ} {F f g : ℝ → ℝ} (h : Response lam σ g F)
    (hl : 0 < lam) (hf : Measurable f) (hg : Measurable g)
    {v : ℝ≥0∞} (hv : v ≠ ⊤) (hc : cost lam σ f g ≤ v) (s : ℝ) :
    |F s| ≤ Real.sqrt ((allowance lam σ s v).toReal/lam) + |σ*s| := by
  have hm : Measurable (fun x => action lam σ g x (f x)) := by
    have hn := (noise_lsc hg).measurable
    unfold action
    fun_prop
  have he (x : ℝ) := ((h s).2 (f x)).trans (compare_action hl σ g s x (f x))
  have hi := lintegral_mono (μ := normal) (f := fun _ => action lam σ g s (F s))
    (g := fun x => action lam σ g x (f x) + action lam σ g x (f x) +
      ENNReal.ofReal ((2*lam)*(σ*x-σ*s)^2)) he
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_right _ (by fun_prop),
    lintegral_add_left hm,←action_cost hl σ hf g] at hi
  exact action_bound hl (allowance_finite lam σ s hv) (hi.trans (add_le_add (add_le_add hc hc) le_rfl))

end Witsenhausen

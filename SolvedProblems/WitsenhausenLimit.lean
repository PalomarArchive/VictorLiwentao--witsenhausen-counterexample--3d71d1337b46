module
public import SolvedProblems.WitsenhausenCost

/-! The limiting decoder and global optimality step from §5. An arbitrary
a.e. convergent sequence of Borel encoders suffices for these results.
Uniform integrability of the encoders is unnecessary for the posterior. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory Filter
open scoped Topology ENNReal

theorem posterior_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ℝ → ℝ} (hf : Measurable f) {F : ι → ℝ → ℝ} (hF : ∀ i, Measurable (F i))
    (h : ∀ᵐ s ∂normal, Tendsto (fun i => F i s) l (𝓝 (f s)))
    {Z : ι → ℝ} {z : ℝ} (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => bayes (F i) (Z i)) l (𝓝 (bayes f z)) := by
  have hk (s : ℝ) (hs : Tendsto (fun i => F i s) l (𝓝 (f s))) :
      Tendsto (fun i => kernel (Z i) (F i s)) l (𝓝 (kernel z (f s))) :=
    ((((hz.sub hs).pow 2).div_const 2).neg).rexp
  apply Tendsto.div _ _ (mass_pos hf z).ne'
  · unfold first
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 6+2*z^2)
      (.of_forall fun i => (int_first (hF i) _).aestronglyMeasurable) ?_
      (integrable_const _) (h.mono fun s hs => hs.mul (hk s hs))
    have near : ∀ᶠ i in l, 5+2*(Z i)^2 < 6+2*z^2 :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (hz.pow 2))).eventually
        (gt_mem_nhds (by linarith : 5+2*z^2 < 6+2*z^2))
    filter_upwards [near] with i hi
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (kernel_pos _ _)]
    have hi' := squared_bound (Z i) 0 (F i s)
    simp only [sub_zero] at hi'
    have ha : |F i s| ≤ (F i s)^2 + 1 := by
      nlinarith [sq_nonneg (|F i s| - 1), sq_abs (F i s)]
    nlinarith [mul_le_mul_of_nonneg_right ha (kernel_pos (Z i) (F i s)).le,
      kernel_le (Z i) (F i s)]
  · unfold mass
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun i => (int_kernel (hF i) _).aestronglyMeasurable) ?_
      (integrable_const _) (h.mono hk)
    exact .of_forall fun i => ae_of_all _ fun s => by
      rw [Real.norm_eq_abs,abs_of_pos (kernel_pos _ _)]
      exact kernel_le _ _

theorem continuous_bayes {f : ℝ → ℝ} (hf : Measurable f) : Continuous (bayes f) :=
  continuous_iff_continuousAt.mpr fun _ => posterior_tendsto hf (F := fun _ => f)
    (fun _ => hf) (ae_of_all _ fun _ => tendsto_const_nhds) tendsto_id

variable {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (hf : Measurable f) (hF : ∀ i, Measurable (F i))
    (h : ∀ᵐ s ∂normal, Tendsto (fun i => F i s) atTop (𝓝 (f s)))
include hf hF h

theorem decoder_convergence : TendstoLocallyUniformly (fun i => bayes (F i)) (bayes f) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  have a : Tendsto (fun p : ℕ × ℝ => bayes f p.2) (atTop ×ˢ 𝓝 z) (𝓝 (bayes f z)) :=
    ((continuous_bayes hf).tendsto z).comp tendsto_snd
  have b : Tendsto (fun p : ℕ × ℝ => bayes (F p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (bayes f z)) :=
    posterior_tendsto hf (F := fun p : ℕ × ℝ => F p.1) (fun p => hF p.1)
      (h.mono fun _ hs => hs.comp tendsto_fst) tendsto_snd
  exact (a.prodMk_nhds b).mono_right (nhds_le_uniformity _)

omit hf hF h in
def integrand (lam σ : ℝ) (a : ℝ → ℝ) (x : ℝ × ℝ) :=
  ENNReal.ofReal lam * ENNReal.ofReal ((a x.1 - σ*x.1)^2) +
    ENNReal.ofReal ((a x.1 - bayes a (a x.1 + x.2))^2)

omit hF h in
theorem measurable_integrand (lam σ : ℝ) : Measurable (integrand lam σ f) := by
  have := measurable_bayes hf
  unfold integrand
  fun_prop

omit hF h in
theorem reduced_eq (lam σ : ℝ) : reduced lam σ f =
    ∫⁻ x, integrand lam σ f x ∂normal.prod normal := by
  rw [lintegral_prod _ (measurable_integrand hf lam σ).aemeasurable]
  unfold integrand reduced cost estimation
  simp_rw [lintegral_add_left measurable_const, lintegral_const,measure_univ,mul_one]
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop)]

theorem reduced_lsc (lam σ : ℝ) :
    reduced lam σ f ≤ liminf (fun i => reduced lam σ (F i)) atTop := by
  rw [reduced_eq hf]
  simp_rw [reduced_eq (hF _)]
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le
    (fun i => measurable_integrand (hF i) lam σ))
  have hp : ∀ᵐ x ∂normal.prod normal, Tendsto (fun i => F i x.1) atTop (𝓝 (f x.1)) :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [hp] with x hx
  have hd := posterior_tendsto hf hF h (hx.add (tendsto_const_nhds (x := x.2)))
  have ht : Tendsto (fun i => integrand lam σ (F i) x) atTop (𝓝 (integrand lam σ f x)) :=
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      ((hx.sub (tendsto_const_nhds (x := σ*x.1))).pow 2)) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.tendsto_ofReal ((hx.sub hd).pow 2))
  exact ht.liminf_eq.ge

theorem optimal_limit (lam σ : ℝ)
    (costs : Tendsto (fun i => reduced lam σ (F i)) atTop (𝓝 (value lam σ))) :
    cost lam σ f (bayes f) = value lam σ := by
  apply le_antisymm
  · exact (reduced_lsc hf hF h lam σ).trans_eq costs.liminf_eq
  · rw [value_eq_reduced]
    exact iInf_le _ (⟨f,hf⟩ : Policy)
end Witsenhausen

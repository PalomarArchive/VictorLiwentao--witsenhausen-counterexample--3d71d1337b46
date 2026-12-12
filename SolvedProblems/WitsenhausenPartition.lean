module
public import SolvedProblems.WitsenhausenPieces
public import SolvedProblems.WitsenhausenJensen

/-! Lemma 2.2 of the inverse threshold paper, including the piece count. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set MeasureTheory

theorem partition_from_zeros {H r : ℝ → ℝ} (h : Tilts H r) (hd : Differentiable ℝ H)
    (hd' : Continuous (deriv H)) (hd'' : Continuous (deriv (deriv H)))
    {x y : ℝ} (hxy : x ≤ y) (S : Finset ℝ)
    (hz : ∀ t ∈ Ioo x y, deriv (deriv H) t = 0 → t ∈ S) :
    ∃ n, n ≤ 3*(S.card+1) ∧ Pieces (threshold r) (deriv H) x y n := by
  classical
  by_cases he : (S.filter (· ∈ Ioo x y)).Nonempty
  · let a := (S.filter (· ∈ Ioo x y)).min' he
    obtain ⟨ha,hl,hu⟩ := Finset.mem_filter.mp (Finset.min'_mem _ he)
    have left (t : ℝ) (ht : t ∈ Ioo x a) (e : deriv (deriv H) t = 0) : False := by
      have ht' : t ∈ Ioo x y := ⟨ht.1,ht.2.trans hu⟩
      exact ht.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz t ht' e,ht'⟩))
    obtain ⟨i,hi,hi'⟩ := h.three_pieces hd hl.le hd' (curvature_sign hd' hd'' left)
    have right (t : ℝ) (ht : t ∈ Ioo a y) (e : deriv (deriv H) t = 0) : t ∈ S.erase a :=
      Finset.mem_erase.mpr ⟨ht.1.ne',hz t ⟨hl.trans ht.1,ht.2⟩ e⟩
    obtain ⟨j,hj,hj'⟩ := partition_from_zeros h hd hd' hd'' hu.le (S.erase a) right
    have hlt : (S.erase a).card < S.card := Finset.card_erase_lt_of_mem ha
    exact ⟨i+j,by omega,.join hi' hj'⟩
  · have hn (t : ℝ) (ht : t ∈ Ioo x y) (e : deriv (deriv H) t = 0) : False :=
      he ⟨t,Finset.mem_filter.mpr ⟨hz t ht e,ht⟩⟩
    obtain ⟨i,hi,hi'⟩ := h.three_pieces hd hxy hd' (curvature_sign hd' hd'' hn)
    exact ⟨i,by omega,hi'⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem ha

variable {lam σ B R : ℝ} {f g b : ℝ → ℝ}

/-- Every optimal inverse threshold identified by the distribution of
the encoder admits the stated partition and satisfies both growth tests.
The analytic part is the derivative of the original normalized cost. -/
theorem counting_skipped_intervals (h : ParameterBox lam σ B)
    (hf : Measurable f) (hg : Measurable g) (opt : cost lam σ f g = value lam σ)
    (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t))) (hR : 32*B^2 ≤ R) :
    (∃ n : ℕ, (n:ℝ) ≤ 256*R^2 ∧ Pieces b (deriv (normalized lam σ (bayes f))) (-R) R n) ∧
    (∀ t, |t| ≤ R → |b t| ≤ 9*(32*B^4)*R) ∧
    (∀ t, t*b t ≥ t^2/(2*B)-32*B^4) := by
  obtain ⟨h₁,h₂⟩ := threshold_growth h hf hg opt hu
  refine ⟨?_,h₁ R hR,h₂⟩
  obtain ⟨r,hr,rfl⟩ := optimal_tilt_threshold h.lam_pos h.sigma hf hg opt hu
  obtain ⟨hd,hd',he⟩ := normalized_smooth h.lam_pos h.sigma hf opt
  have hc : Continuous (deriv (deriv (normalized lam σ (bayes f)))) := by
    have hF := entireLoss_differentiable lam σ (measurable_bayes hf)
      (noise_finite h.lam_pos h.sigma hf opt)
    have hh := Complex.continuous_re.comp
      (hF.deriv.deriv.continuous.comp Complex.continuous_ofReal)
    simpa only [Function.comp_def,he,Complex.ofReal_re] using hh
  obtain ⟨S,hS,_,hcard⟩ := curvature_zeros h hf opt hR
  have h64 := (radius_large h hR).1
  obtain ⟨n,hn,hp⟩ := partition_from_zeros hr hd hd'.continuous hc
    (show -R ≤ R by linarith) S (fun t ht he' => (hS t).mpr ⟨⟨ht.1.le,ht.2.le⟩,he'⟩)
  refine ⟨n,?_,hp⟩
  have hn' : (n:ℝ) ≤ 3*((S.card:ℝ)+1) := by exact_mod_cast hn
  nlinarith

end Witsenhausen

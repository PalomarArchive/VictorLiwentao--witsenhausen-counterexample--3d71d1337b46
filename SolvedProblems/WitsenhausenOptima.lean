module
public import SolvedProblems.WitsenhausenControls
public import SolvedProblems.WitsenhausenStatement

/-! The statements of `Solution.lean`. The first part proves that the definitions of
`WitsenhausenStatement` agree with those used in the other modules. The second part identifies
the paths described there with the paths of the search tree. The rest derives the value, the
selected pair and all optimal pairs from `Witsenhausen.value_selection`. -/
@[expose] public section
noncomputable section
namespace WitsenhausenProblem
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {lam σ : ℝ} {B : ℕ}

/-! ### Agreement of the definitions -/

theorem tau_eq (B n : ℕ) : tau B n = Witsenhausen.tau B n := (Witsenhausen.tau_eq B n).symm

theorem radius_eq (B n : ℕ) : (radius B n : ℝ) = Witsenhausen.radius B n :=
  Witsenhausen.Grid.rNat_eq B n

theorem observation_eq (B n : ℕ) :
    (observationRadius B n : ℝ) = Witsenhausen.scoreRadius B n := by
  rw [Witsenhausen.scoreRadius,← radius_eq,observationRadius]
  push_cast
  rfl

theorem window_eq (B n : ℕ) : window B n = Witsenhausen.Grid.window B n := by
  rw [window,radius_eq]
  rfl

theorem valueBound_eq (B n : ℕ) : valueBound B n = Witsenhausen.Grid.K B n := by
  rw [valueBound,radius_eq]
  rfl

theorem word_iff {P A : ℝ → ℝ} {δ η K x y : ℝ} {i k : ℕ} :
    Word P δ η K i k x y A ↔ Witsenhausen.Grid.Word P δ η K i k x y A := by
  constructor
  · intro h
    induction h with
    | piece i hx hy hlt hq => exact .single i hx hy hlt hq
    | join _ _ hl hr => exact .join hl hr
  · intro h
    induction h with
    | single i hx hy hlt hq => exact .piece i hx hy hlt hq
    | join _ _ hl hr => exact .join hl hr

theorem admissible_iff {n : ℕ} {a : ℝ → ℝ} :
    Admissible B n a ↔ Witsenhausen.Grid.Admissible B n a := by
  unfold Admissible
  simp only [word_iff,window_eq,valueBound_eq,tau_eq,radius_eq]
  exact Iff.rfl

theorem moment_eq (n : ℕ) (c : ℝ) (a : ℝ → ℝ) {u w : ℝ → ℝ} (h : ∀ t, deriv u t = w t) :
    moment B n c a u = Witsenhausen.Score.substitute (Witsenhausen.Score.width B n)
      (Witsenhausen.radius B n) c a u w := by
  unfold moment
  simp only [h]
  rw [window_eq,radius_eq]
  rfl

theorem denominator_eq (n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) :
    denominator B n c a z = Witsenhausen.Score.massPoly B n c a z :=
  moment_eq n c a fun t => (Witsenhausen.Score.shifted_deriv _ z t).deriv

theorem numerator_eq (n : ℕ) (c : ℝ) (a : ℝ → ℝ) (z : ℝ) :
    numerator B n c a z = Witsenhausen.Score.firstPoly B n c a z := by
  refine moment_eq n c a fun t => ?_
  have h := (hasDerivAt_id' t).mul (Witsenhausen.Score.shifted_deriv (Witsenhausen.Score.width B n) z t)
  exact h.deriv.trans (by ring)

theorem second_eq (n : ℕ) (c : ℝ) (a : ℝ → ℝ) :
    moment B n c a (fun t => t^2) = Witsenhausen.Score.second (Witsenhausen.Score.width B n)
      (Witsenhausen.radius B n) c a :=
  moment_eq n c a fun t => by simp

theorem observation_pos (B n : ℕ) : 0 < Witsenhausen.scoreRadius B n := by
  rw [← observation_eq]
  have h : 0 < observationRadius B n := by unfold observationRadius height; omega
  exact_mod_cast h

theorem cellStart_eq (B n : ℕ) (z : ℝ) : cellStart B n z =
    Witsenhausen.Score.leftEnd (Witsenhausen.scoreRadius B n)
      (Witsenhausen.scoreRadius B n + Witsenhausen.radius B n) z := by
  have hz := observation_pos B n
  have hr : 0 ≤ Witsenhausen.radius B n := by rw [← radius_eq]; positivity
  have hs : Witsenhausen.Score.step (Witsenhausen.scoreRadius B n)
      (Witsenhausen.scoreRadius B n + Witsenhausen.radius B n) =
      1/(10*(Witsenhausen.scoreRadius B n + Witsenhausen.radius B n)) := by
    have hc : 20*Witsenhausen.scoreRadius B n *
        (Witsenhausen.scoreRadius B n + Witsenhausen.radius B n) =
        ((20*observationRadius B n*(observationRadius B n + radius B n) : ℕ) : ℝ) := by
      push_cast
      rw [observation_eq,radius_eq]
    rw [Witsenhausen.Score.step,Witsenhausen.Score.cells,hc,Nat.ceil_natCast,← hc]
    field_simp
    norm_num
  unfold cellStart Witsenhausen.Score.leftEnd
  simp only [hs,observation_eq,radius_eq]

theorem quotient_integral (n : ℕ) (c : ℝ) (a : ℝ → ℝ) :
    ∫ z in Icc (-(observationRadius B n : ℝ)) (observationRadius B n), quotient B n c a z =
      ∫ z, Witsenhausen.Score.integrand B n c a z := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext z
  rw [indicator_apply]
  unfold Witsenhausen.Score.integrand
  simp only [observation_eq,mem_Icc,← abs_le]
  split_ifs
  · unfold quotient
    simp only [denominator_eq,numerator_eq,cellStart_eq]
    rfl
  · rfl

theorem estimator_eq (n : ℕ) (c : ℝ) (a : ℝ → ℝ) :
    estimator B n c a = Witsenhausen.Score.finiteDecoder B n c a := by
  funext z
  simp only [estimator,Witsenhausen.Score.finiteDecoder,observation_eq,numerator_eq,
    denominator_eq]

theorem ParameterBound.toBox (h : ParameterBound lam σ B) : Witsenhausen.ParameterBox lam σ B :=
  ⟨by exact_mod_cast h.two_le,h.lam_lower,h.lam_upper,h.sigma_lower,h.sigma_upper⟩

/-- The same approximations for the other modules. -/
def Inputs.toLibrary (r : Inputs lam σ B) : Witsenhausen.Score.Inputs lam σ B where
  l := r.l
  s := r.s
  c := r.c
  hl n := by rw [← tau_eq]; exact r.lam_error n
  hs n := by rw [← tau_eq]; exact r.sigma_error n
  hc := r.constant_error

/-- The same list for the other modules. -/
def Catalogue.toLibrary (d : Catalogue B) : Witsenhausen.Grid.Catalogue B where
  ids := d.entries
  decode := d.threshold
  exact_list n a := admissible_iff.symm.trans (d.complete n a)

theorem score_eq (r : Inputs lam σ B) (n : ℕ) (a : ℝ → ℝ) :
    score r n a = Witsenhausen.Score.score B n (r.l n) (r.s n) (r.c n) a := by
  unfold score
  rw [second_eq,quotient_integral,window_eq]
  rfl

/-! ### Paths of the search tree -/

/-- The scores used by the search. -/
abbrev scores (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B) :
    ℕ → ℕ → ℚ := Witsenhausen.Score.scores box.toBox r.toLibrary d.toLibrary

/-- The finite lists and scores used by the search. -/
abbrev lists (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B) :
    Witsenhausen.Lists := d.toLibrary.lists box.toBox (scores box r d)

/-- The tree used by the search. -/
abbrev tree (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B) :
    Witsenhausen.Tree := (lists box r d).tree B

theorem score_entry (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {n i : ℕ} (hi : i ∈ d.entries n) :
    score r n (d.threshold n i) = (scores box r d n i : ℝ) :=
  (score_eq r n _).trans
    (Witsenhausen.Score.scores_eq box.toBox r.toLibrary d.toLibrary hi).symm

theorem retained_iff (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    (n i : ℕ) : Retained r d n i ↔ i ∈ (tree box r d).nodes n := by
  let L := lists box r d
  change _ ↔ i ∈ (L.words n).filter fun i => L.score n i ≤ L.v n + Witsenhausen.tauQ B n ^ 12
  rw [Finset.mem_filter]
  refine and_congr_right fun hi => ⟨fun h => ?_,fun h j hj => ?_⟩
  · obtain ⟨j,hj,hv⟩ := L.attained n
    have h' := h j hj
    rw [score_entry box r d hi,score_entry box r d hj,tau_eq] at h'
    rw [← hv]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact h'
  · rw [score_entry box r d hi,score_entry box r d hj,tau_eq]
    have h' : scores box r d n i ≤ scores box r d n j + Witsenhausen.tauQ B n ^ 12 :=
      h.trans (by gcongr; exact L.v_le hj)
    have hc := (Rat.cast_le (K := ℝ)).mpr h'
    push_cast at hc
    exact hc

theorem linked_iff (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {n i j : ℕ} (hi : i ∈ d.entries n) (hj : j ∈ d.entries (n+1)) :
    Linked d n i j ↔ (tree box r d).edge n i j = true := by
  have h := (d.toLibrary.accurate box.toBox
    (Witsenhausen.Score.scores_accurate box.toBox r.toLibrary d.toLibrary)).edge n i j hi hj
  simp only [Witsenhausen.Lists.tree,Bool.and_eq_true,decide_eq_true_eq]
  unfold Linked
  rw [window_eq,tau_eq]
  exact ⟨fun hl => ⟨⟨hi,hj⟩,h.mpr hl⟩,fun he => h.mp he.2⟩

theorem infinite_iff (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    (x : ℕ → ℕ) : IsInfinitePath r d x ↔ (tree box r d).Infinite x := by
  refine ⟨fun h => ⟨fun n => (retained_iff box r d n _).mp (h.1 n),fun n =>
    (linked_iff box r d (h.1 n).1 (h.1 (n+1)).1).mp (h.2 n)⟩,fun h => ?_⟩
  have hr (n : ℕ) := (retained_iff box r d n _).mpr (h.1 n)
  exact ⟨hr,fun n => (linked_iff box r d (hr n).1 (hr (n+1)).1).mpr (h.2 n)⟩

theorem entry_eq (p : List ℕ) (j : ℕ) : Witsenhausen.Tree.entry p j = p.getD j 0 := by
  rw [Witsenhausen.Tree.entry,List.getD_eq_getElem?_getD]

/-- A list satisfying the node and edge conditions is one of the enumerated paths. -/
theorem mem_paths (T : Witsenhausen.Tree) {n : ℕ} {p : List ℕ} (hl : p.length = n+1)
    (hn : ∀ j ≤ n, Witsenhausen.Tree.entry p j ∈ T.nodes j)
    (he : ∀ j < n, T.edge j (Witsenhausen.Tree.entry p j) (Witsenhausen.Tree.entry p (j+1))) : p ∈ T.paths n := by
  induction n generalizing p with
  | zero =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
    exact Finset.mem_image.mpr ⟨i,hn 0 le_rfl,rfl⟩
  | succ n ih =>
    have hp : p ≠ [] := by rintro rfl; simp at hl
    obtain ⟨q,i,rfl⟩ : ∃ q i, p = q ++ [i] := ⟨_,_,(List.dropLast_append_getLast hp).symm⟩
    have hq : q.length = n+1 := by simpa using hl
    have hs (j : ℕ) (hj : j ≤ n) : Witsenhausen.Tree.entry (q ++ [i]) j = Witsenhausen.Tree.entry q j := by
      simp [Witsenhausen.Tree.entry,List.getElem?_append_left (show j < q.length by omega)]
    have hi : Witsenhausen.Tree.entry (q ++ [i]) (n+1) = i := by
      simp [Witsenhausen.Tree.entry,← hq]
    rw [Witsenhausen.Tree.paths]
    refine Finset.mem_biUnion.mpr ⟨q,ih hq (fun j hj => ?_) (fun j hj => ?_),
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
    · rw [← hs j hj]; exact hn j (by omega)
    · rw [← hs j (by omega),← hs (j+1) (by omega)]; exact he j (by omega)
    · rw [← hi]; exact hn _ le_rfl
    · have h := he n (by omega)
      rwa [hs n le_rfl,hi] at h

theorem path_iff (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    (n : ℕ) (p : List ℕ) : IsPath r d n p ↔ p ∈ (tree box r d).paths n := by
  constructor
  · rintro ⟨hl,hr,he⟩
    refine mem_paths _ hl (fun j hj => ?_) fun j hj => ?_
    · rw [entry_eq]; exact (retained_iff box r d j _).mp (hr j hj)
    · rw [entry_eq,entry_eq]
      exact (linked_iff box r d (hr j hj.le).1 (hr (j+1) hj).1).mp (he j hj)
  · intro hp
    have hr (j : ℕ) (hj : j ≤ n) : Retained r d j (p.getD j 0) := by
      apply (retained_iff box r d j _).mpr
      have h := Witsenhausen.Tree.terminal (Witsenhausen.Tree.restrict_path hp hj)
      have he : Witsenhausen.Tree.entry (p.take (j+1)) j = Witsenhausen.Tree.entry p j := by simp [Witsenhausen.Tree.entry]
      rwa [he,entry_eq] at h
    refine ⟨Witsenhausen.Tree.path_length hp,hr,fun j hj => ?_⟩
    apply (linked_iff box r d (hr j hj.le).1 (hr (j+1) hj).1).mpr
    have h := Witsenhausen.Tree.step hp hj
    rwa [entry_eq,entry_eq] at h

theorem first_path (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    (alive : ∀ n, ((tree box r d).paths n).Nonempty) (n : ℕ) :
    IsFirstPath r d n ((tree box r d).first alive n) := by
  refine ⟨(path_iff box r d n _).mpr (Witsenhausen.Tree.first_mem _ alive n),fun q hq => ?_⟩
  have h : (tree box r d).first alive n ≤ q :=
    Finset.min'_le _ _ ((path_iff box r d n q).mp hq)
  exact h.eq_or_lt

theorem limit_growth {C : ℝ} (hB : 0 < (B:ℝ)) {b : ℝ → ℝ} (h : ∀ t, Witsenhausen.growth B C t (b t)) :
    Tendsto b atBot atBot ∧ Tendsto b atTop atTop := by
  have hc : 0 < (2*(B:ℝ))⁻¹ := by positivity
  have hg (t : ℝ) : t^2*(2*(B:ℝ))⁻¹ - C - |t| ≤ t*b t := by
    have h' := h t
    rwa [Witsenhausen.growth,div_eq_mul_inv] at h'
  constructor
  · have hl : Tendsto (fun t : ℝ => t*(2*(B:ℝ))⁻¹ + (|C|+1)) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_mul_const hc)
    refine tendsto_atBot_mono' _ ?_ hl
    filter_upwards [eventually_le_atBot (-1:ℝ)] with t ht
    have h' := hg t
    rw [abs_of_neg (by linarith)] at h'
    have hC : C ≤ -t*|C| := by nlinarith [le_abs_self C,abs_nonneg C]
    nlinarith
  · have hl : Tendsto (fun t : ℝ => t*(2*(B:ℝ))⁻¹ + -(|C|+1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hc)
    refine tendsto_atTop_mono' _ ?_ hl
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have h' := hg t
    rw [abs_of_pos (by linarith)] at h'
    have hC : C ≤ t*|C| := by nlinarith [le_abs_self C,abs_nonneg C]
    nlinarith

theorem threshold_limit (box : ParameterBound lam σ B) (d : Catalogue B) {x : ℕ → ℕ}
    (hx : ∀ n, x n ∈ d.entries n) {b : ℝ → ℝ}
    (hb : Witsenhausen.Converges lam σ B (fun n => d.threshold n (x n)) b) :
    IsThresholdLimit (fun n => d.threshold n (x n)) b := by
  have hp : 0 < B := by exact_mod_cast box.toBox.pos
  refine ⟨hb.1,hb.2.1,limit_growth (C := 32*(B:ℝ)^4) box.toBox.pos fun t => ?_⟩
  have hl : Tendsto (fun n => d.threshold n (x n) t) atTop (𝓝 (b t)) :=
    hb.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)
  apply ge_of_tendsto (hl.const_mul t)
  filter_upwards [Witsenhausen.eventually_mem_window (Witsenhausen.radius_top hp) t] with n hn
  exact ((d.toLibrary.valid (hx n)).2 t hn).2

/-! ### Controls -/

/-- The controls given by a limit of thresholds. -/
theorem limit_controls (hs : 0 < σ) {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (hb : Witsenhausen.Converges lam σ B a b) :
    Measurable (fun x => inverse b (x/σ) - x) ∧
      Measurable (fun z => -posteriorMean (inverse b) z) ∧
      objective lam σ (fun x => inverse b (x/σ) - x)
        (fun z => -posteriorMean (inverse b) z) = optimum lam σ := by
  obtain ⟨_,_,hf,hg,_,_,_,hc⟩ := hb
  have hf' : Measurable (inverse b) := hf
  have hg' : Measurable (posteriorMean (inverse b)) := hg
  exact ⟨by fun_prop,by fun_prop,(Witsenhausen.Controls.backward lam hs hf hg).trans
    (hc.trans (Witsenhausen.Controls.optimum_eq lam hs).symm)⟩

/-- The cost does not change on null sets of the initial law and of the line. -/
theorem objective_congr (lam σ : ℝ) {u₁ u₂ w₁ w₂ : ℝ → ℝ}
    (h₁ : u₁ =ᵐ[prior σ] w₁) (h₂ : u₂ =ᵐ[volume] w₂) :
    objective lam σ u₁ u₂ = objective lam σ w₁ w₂ := by
  have hn (y : ℝ) : ∀ᵐ n ∂normal, u₂ (y+n) = w₂ (y+n) :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
      ((measurePreserving_add_left volume y).quasiMeasurePreserving.ae h₂)
  unfold objective
  congr 1
  · congr 1
    exact lintegral_congr_ae (h₁.mono fun x hx => by simp only [hx])
  · refine lintegral_congr_ae (h₁.mono fun x hx => ?_)
    simp only [hx]
    exact lintegral_congr_ae ((hn (x+w₁ x)).mono fun n h => by simp only [h])

theorem prior_eq (σ : ℝ) : prior σ = normal.map (fun s => σ*s) := by
  simp [prior,normal,gaussianReal_map_const_mul]

theorem catalogue_exists (B : ℕ) : Nonempty (Catalogue B) := by
  obtain ⟨d⟩ := Witsenhausen.Grid.catalogue_exists B
  exact ⟨⟨d.ids,d.decode,fun n a => admissible_iff.trans (d.exact_list n a)⟩⟩

theorem exists_construction (hl : 0 < lam) (hs : 0 < σ) :
    ∃ B : ℕ, ParameterBound lam σ B ∧ Nonempty (Inputs lam σ B) ∧ Nonempty (Catalogue B) := by
  obtain ⟨B,box⟩ := Witsenhausen.Score.parameter_box_exists hl hs
  obtain ⟨r,_,_⟩ := Witsenhausen.Score.inputs_exist lam σ B
  refine ⟨B,⟨by exact_mod_cast box.size,box.lam_lo,box.lam_hi,box.sigma_lo,box.sigma_hi⟩,
    ⟨⟨r.l,r.s,r.c,fun n => ?_,fun n => ?_,r.hc⟩⟩,catalogue_exists B⟩
  · rw [tau_eq]; exact r.hl n
  · rw [tau_eq]; exact r.hs n

theorem optimum_eq (hs : 0 < σ) : optimum lam σ = Witsenhausen.value lam σ :=
  Witsenhausen.Controls.optimum_eq lam hs

theorem cost_estimate (box : ParameterBound lam σ B) (r : Inputs lam σ B) :
    optimum lam σ ≠ ⊤ ∧ ∃ v : ℕ → ℚ,
      (∀ n, {a | Admissible B n a}.Finite ∧
        IsLeast (score r n '' {a | Admissible B n a}) (v n)) ∧
      (∀ n, v n - 2 * tau B n ^ 16 ≤ (optimum lam σ).toReal ∧
        (optimum lam σ).toReal ≤ v n + tau B n ^ 16) ∧
      Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (optimum lam σ).toReal) := by
  obtain ⟨d⟩ := catalogue_exists B
  let L := lists box r d
  have hc := (d.toLibrary.accurate box.toBox
    (Witsenhausen.Score.scores_accurate box.toBox r.toLibrary d.toLibrary)).certificate
  simp only [optimum_eq box.toBox.sigma,tau_eq]
  refine ⟨Witsenhausen.value_finite lam σ,L.v,fun n => ⟨?_,?_,?_⟩,hc,?_⟩
  · simpa only [admissible_iff] using Witsenhausen.Grid.finite_admissible B n
  · obtain ⟨i,hi,he⟩ := L.attained n
    refine ⟨d.threshold n i,(d.complete n _).mpr ⟨i,hi,rfl⟩,?_⟩
    rw [score_entry box r d hi]
    exact congrArg Rat.cast he
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (d.complete n a).mp ha
    rw [score_entry box r d hi]
    exact_mod_cast L.v_le hi
  · let V := (Witsenhausen.value lam σ).toReal
    have ht := Witsenhausen.tau_pow_zero B 16 (by decide)
    have h₁ : Tendsto (fun n => V - Witsenhausen.tau B n^16) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.sub ht
    have h₂ : Tendsto (fun n => V + 2*Witsenhausen.tau B n^16) atTop (𝓝 V) := by
      simpa using tendsto_const_nhds.add (ht.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
      (fun n => by linarith [(hc n).2]) fun n => by linarith [(hc n).1]

theorem level_controls (box : ParameterBound lam σ B) (r : Inputs lam σ B) (n : ℕ)
    {a : ℝ → ℝ} (ha : Admissible B n a)
    (hmin : ∀ a', Admissible B n a' → score r n a ≤ score r n a') :
    let u₁ : ℝ → ℝ := fun x => encode (radius B n) a (x/σ) - x
    let u₂ : ℝ → ℝ := fun z => -estimator B n (r.c n) a z
    Measurable u₁ ∧ Measurable u₂ ∧
      (∀ z : ℝ, |z| ≤ observationRadius B n → 0 < denominator B n (r.c n) a z) ∧
      objective lam σ u₁ u₂ ≤ optimum lam σ + ENNReal.ofReal ((1/2)^((n+1)^2)) := by
  obtain ⟨d⟩ := catalogue_exists B
  let L := lists box r d
  obtain ⟨i,hi,rfl⟩ := (d.complete n a).mp ha
  have hv : scores box r d n i = L.v n := by
    obtain ⟨j,hj,he⟩ := L.attained n
    refine le_antisymm ?_ (L.v_le hi)
    rw [← he]
    have h := hmin _ ((d.complete n _).mpr ⟨j,hj,rfl⟩)
    rw [score_entry box r d hi,score_entry box r d hj] at h
    exact_mod_cast h
  have h := Witsenhausen.Score.certified_minimum box.toBox r.toLibrary d.toLibrary
    (p := (n+1)^2) le_rfl hi hv
  have hf : Measurable (encode (radius B n) (d.threshold n i)) :=
    (Witsenhausen.encode_mono _ _).measurable
  have hg : Measurable (estimator B n (r.c n) (d.threshold n i)) := by
    rw [estimator_eq]; exact h.measurable
  refine ⟨by fun_prop,by fun_prop,fun z hz => ?_,?_⟩
  · rw [denominator_eq]
    exact h.positive z (by rwa [← observation_eq])
  · refine (Witsenhausen.Controls.backward lam box.toBox.sigma hf hg).trans_le ?_
    rw [optimum_eq box.toBox.sigma,estimator_eq,radius_eq]
    exact h.cost_bound

theorem selected_pair (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B) :
    ∃ p : ℕ → List ℕ, (∀ n, IsFirstPath r d n (p n)) ∧
      ∃ b, IsThresholdLimit (fun n => d.threshold n ((p n).getD n 0)) b ∧
        Measurable (fun x => inverse b (x/σ) - x) ∧
        Measurable (fun z => -posteriorMean (inverse b) z) ∧
        objective lam σ (fun x => inverse b (x/σ) - x)
          (fun z => -posteriorMean (inverse b) z) = optimum lam σ := by
  obtain ⟨alive,b,hb⟩ :=
    (Witsenhausen.value_selection box.toBox r.toLibrary d.toLibrary).selected
  have hp := first_path box r d alive
  simp only [entry_eq] at hb
  exact ⟨_,hp,b,threshold_limit box d (fun n => ((hp n).1.2.1 n le_rfl).1) hb,
    limit_controls box.toBox.sigma hb⟩

theorem path_pair (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {x : ℕ → ℕ} (hx : IsInfinitePath r d x) :
    ∃ b, IsThresholdLimit (fun n => d.threshold n (x n)) b ∧
      Measurable (fun y => inverse b (y/σ) - y) ∧
      Measurable (fun z => -posteriorMean (inverse b) z) ∧
      objective lam σ (fun y => inverse b (y/σ) - y)
        (fun z => -posteriorMean (inverse b) z) = optimum lam σ := by
  obtain ⟨b,hb⟩ := (Witsenhausen.value_selection box.toBox r.toLibrary d.toLibrary).paths x
    ((infinite_iff box r d x).mp hx)
  exact ⟨b,threshold_limit box d (fun n => (hx.1 n).1) hb,limit_controls box.toBox.sigma hb⟩

theorem all_pairs (box : ParameterBound lam σ B) (r : Inputs lam σ B) (d : Catalogue B)
    {u₁ u₂ : ℝ → ℝ} (h₁ : Measurable u₁) (h₂ : Measurable u₂) :
    objective lam σ u₁ u₂ = optimum lam σ ↔
      ∃ x b, IsInfinitePath r d x ∧ IsThresholdLimit (fun n => d.threshold n (x n)) b ∧
        u₁ =ᵐ[prior σ] (fun y => inverse b (y/σ) - y) ∧
        u₂ =ᵐ[volume] (fun z => -posteriorMean (inverse b) z) := by
  have hs := box.toBox.sigma
  constructor
  · intro h
    have h' := (Witsenhausen.Controls.forward lam σ h₁ h₂).symm.trans
      (h.trans (optimum_eq hs))
    obtain ⟨x,b,hx,hb,he,hd⟩ :=
      (Witsenhausen.value_selection box.toBox r.toLibrary d.toLibrary).complete _ _
        (by fun_prop) (by fun_prop) h'
    have hx' := (infinite_iff box r d x).mpr hx
    refine ⟨x,b,hx',threshold_limit box d (fun n => (hx'.1 n).1) hb,?_,
      hd.mono fun z hz => ?_⟩
    · rw [prior_eq]
      have hm : Measurable (fun y => inverse b (y/σ) - y) := (limit_controls hs hb).1
      refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun h₁ hm)).mpr (he.mono fun s h => ?_)
      have h' : σ*s + u₁ (σ*s) = inverse b s := h
      change u₁ (σ*s) = inverse b (σ*s/σ) - σ*s
      rw [mul_div_cancel_left₀ _ hs.ne',← h']
      ring
    · have h' : -u₂ z = posteriorMean (inverse b) z := hz
      change u₂ z = -posteriorMean (inverse b) z
      rw [← h',neg_neg]
  · rintro ⟨x,b,hx,hb,he,hd⟩
    obtain ⟨c,hc,_,_,ho⟩ := path_pair box r d hx
    have hbc : b = c := funext fun t => tendsto_nhds_unique
      (hb.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
      (hc.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
    subst hbc
    rw [objective_congr lam σ he hd,ho]

end WitsenhausenProblem

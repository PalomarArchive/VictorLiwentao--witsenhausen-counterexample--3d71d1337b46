module
public import SolvedProblems.WitsenhausenCurvature

/-! A partition lemma for a differentiable tilt cost. Split at curvature
zeros. Between consecutive splits H' is strictly monotone. Each such
interval has at most three pieces, including the boundary pieces. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open Set Filter

/-- A partition of [x,y] into n positive-length intervals, with both
endpoints included in the equality on each piece. An empty partition is
available only on a degenerate interval. -/
inductive Pieces (b U : ℝ → ℝ) : ℝ → ℝ → ℕ → Prop where
  | empty (x) : Pieces b U x x 0
  | single {x y} (hlt : x < y)
      (he : EqOn b U (Icc x y) ∨ ∃ c, EqOn b (fun _ => c) (Icc x y)) :
      Pieces b U x y 1
  | join {x y z n m} (left : Pieces b U x y n) (right : Pieces b U y z m) :
      Pieces b U x z (n+m)

variable {b U : ℝ → ℝ} {x y : ℝ}

theorem one_piece (h : x ≤ y)
    (he : EqOn b U (Icc x y) ∨ ∃ c, EqOn b (fun _ => c) (Icc x y)) :
    ∃ n, n ≤ 1 ∧ Pieces b U x y n := by
  rcases h.eq_or_lt with rfl|hlt
  · exact ⟨0,by decide,.empty _⟩
  exact ⟨1,le_rfl,.single hlt he⟩

namespace Tilts
variable {H r : ℝ → ℝ} (h : Tilts H r) (hd : Differentiable ℝ H)
include h hd

theorem at_action (s : ℝ) : deriv H (r s) = s ∧ threshold r (r s) = s := by
  have hm : IsLocalMin (fun t => H t - s*t) (r s) := by
    refine Eventually.of_forall fun t => ?_
    change H (r s) - s*r s ≤ H t - s*t
    linarith [h.supports s t]
  have he := hm.hasDerivAt_eq_zero ((hd _).hasDerivAt.sub ((hasDerivAt_id' _).const_mul s))
  have h₁ : deriv H (r s) = s := by linarith
  refine ⟨h₁,?_⟩
  rcases lt_trichotomy (threshold r (r s)) s with hs|hs|hs
  · exact (lt_irrefl _ ((h.cuts _).2 s hs)).elim
  · exact hs
  · exact (lt_irrefl _ ((h.cuts _).1 s hs)).elim

theorem gap_piece (hxy : x ≤ y)
    (hn : ∀ t ∈ Ioo x y, threshold r t ≠ deriv H t) :
    ∃ n, n ≤ 1 ∧ Pieces (threshold r) (deriv H) x y n := by
  have hm := (threshold_spec h.strict.monotone h.unbounded).1
  have he : threshold r y ≤ threshold r x := by
    by_contra! bad
    obtain ⟨s,hs,hs'⟩ := exists_between bad
    obtain ⟨ha,hb⟩ := h.at_action hd s
    exact hn (r s) ⟨(h.cuts _).2 s hs,(h.cuts _).1 s hs'⟩ (hb.trans ha.symm)
  exact one_piece hxy (Or.inr ⟨threshold r x,fun _ ht =>
    le_antisymm ((hm ht.2).trans he) (hm ht.1)⟩)

theorem contact_interval {a c : ℝ} (ha : a ∈ Icc x y) (hc : c ∈ Icc x y)
    (ea : threshold r a = deriv H a) (ec : threshold r c = deriv H c)
    (hs : StrictMonoOn (deriv H) (Icc x y) ∨ StrictAntiOn (deriv H) (Icc x y)) :
    EqOn (threshold r) (deriv H) (Icc a c) := by
  intro t ht
  rcases ht.1.eq_or_lt with hta|hta
  · exact hta ▸ ea
  rcases ht.2.eq_or_lt with htc|htc
  · exact htc.symm ▸ ec
  have hm := (threshold_spec h.strict.monotone h.unbounded).1
  have ht' : t ∈ Icc x y := ⟨ha.1.trans ht.1,ht.2.trans hc.2⟩
  rcases hs with hi|hi
  · have hl : threshold r a < deriv H t := ea.trans_lt (hi ha ht' hta)
    have hu : deriv H t < threshold r c := (hi ht' hc htc).trans_eq ec.symm
    have hr : r (deriv H t) ∈ Icc x y :=
      ⟨ha.1.trans ((h.cuts a).2 _ hl).le,((h.cuts c).1 _ hu).le.trans hc.2⟩
    obtain ⟨he,he'⟩ := h.at_action hd (deriv H t)
    exact (congrArg (threshold r) (hi.injOn hr ht' he)).symm.trans he'
  · have he := hi ha hc (hta.trans htc)
    exact (he.not_ge (ea.symm.trans_le ((hm (hta.trans htc).le).trans_eq ec))).elim

theorem three_pieces (hxy : x ≤ y) (hd' : Continuous (deriv H))
    (hs : StrictMonoOn (deriv H) (Icc x y) ∨ StrictAntiOn (deriv H) (Icc x y)) :
    ∃ n, n ≤ 3 ∧ Pieces (threshold r) (deriv H) x y n := by
  let A := Icc x y ∩ {t | threshold r t = deriv H t}
  have hk : IsCompact A := isCompact_Icc.inter_right (isClosed_eq h.continuous hd')
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha⟩ := hk.exists_isLeast hA
    obtain ⟨c,hc⟩ := hk.exists_isGreatest hA
    have hac := ha.2 hc.1
    obtain ⟨i,hi,h₁⟩ := h.gap_piece hd ha.1.1.1 (fun t ht he =>
      ht.2.not_ge (ha.2 (show t ∈ A from ⟨⟨ht.1.le,ht.2.le.trans ha.1.1.2⟩,he⟩)))
    obtain ⟨j,hj,h₂⟩ := one_piece hac
      (Or.inl (h.contact_interval hd ha.1.1 hc.1.1 ha.1.2 hc.1.2 hs))
    obtain ⟨k,hk',h₃⟩ := h.gap_piece hd hc.1.1.2 (fun t ht he =>
      ht.1.not_ge (hc.2 (show t ∈ A from ⟨⟨hc.1.1.1.trans ht.1.le,ht.2.le⟩,he⟩)))
    exact ⟨i+j+k,by omega,.join (.join h₁ h₂) h₃⟩
  · obtain ⟨i,hi,h₁⟩ := h.gap_piece hd hxy
      (fun t ht he => hA ⟨t,⟨ht.1.le,ht.2.le⟩,he⟩)
    exact ⟨i,by omega,h₁⟩

end Tilts

theorem curvature_sign {H : ℝ → ℝ} (hd : Continuous (deriv H))
    (hd' : Continuous (deriv (deriv H))) (h : ∀ t ∈ Ioo x y, deriv (deriv H) t ≠ 0) :
    StrictMonoOn (deriv H) (Icc x y) ∨ StrictAntiOn (deriv H) (Icc x y) := by
  by_cases hpos : ∀ t ∈ Ioo x y, 0 < deriv (deriv H) t
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hd.continuousOn
    rwa [interior_Icc]
  right
  push Not at hpos
  obtain ⟨t,ht,ht'⟩ := hpos
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hd.continuousOn
  rw [interior_Icc]
  intro u hu
  by_contra! hn
  obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value ht hu hd'.continuousOn
    (show 0 ∈ Icc _ _ from ⟨ht',hn⟩)
  exact h z hz he

end Witsenhausen

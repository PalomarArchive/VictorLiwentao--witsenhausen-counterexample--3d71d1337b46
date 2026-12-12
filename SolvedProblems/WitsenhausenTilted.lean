module
public import SolvedProblems.WitsenhausenCuts

/-! One rounded interval. The tilt dominates the error in the derivative,
including the new portion to the left of the original contact interval. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Set

def tilt (P : ℝ → ℝ) (η : ℝ) (i : ℕ) (x : ℝ) := P x + η*(x + 4*i)

def Allowed (P : ℝ → ℝ) (δ K : ℝ) (Q : ℝ → ℝ) : Prop :=
  Q = P ∨ ∃ c, OnGrid δ c ∧ |c| ≤ K ∧ Q = fun _ => c

structure Control (b U P : ℝ → ℝ) (δ η K L ε : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ η
  left : cut δ (-1) = -1
  mono : Monotone b
  bound : ∀ t ∈ Icc (-1:ℝ) 1, |b t| + δ ≤ K
  lip : Lip b L (-1) 1
  lipU : Lip U L (-1) 1
  lipU' : Lip (deriv U) L (-1) 1
  diff : Differentiable ℝ U
  diffP : Differentiable ℝ P
  approx : ∀ t ∈ Icc (-1:ℝ) 1, |U t - P t| ≤ ε ∧ |deriv U t - deriv P t| ≤ ε
  nn : 0 ≤ L
  budget : ε + δ + 2*L*δ ≤ η

variable {b U P : ℝ → ℝ} {δ η K L ε x y : ℝ}

theorem tilt_mono {Q : ℝ → ℝ} (hd : Differentiable ℝ Q) (i : ℕ)
    (hb : ∀ t ∈ Icc x y, -η ≤ deriv Q t) : MonotoneOn (tilt Q η i) (Icc x y) := by
  have d (t) : HasDerivAt (tilt Q η i) (deriv Q t + η) t := by
    simpa only [mul_one] using! (hd t).hasDerivAt.add
      (((hasDerivAt_id' t).add_const (4*(i:ℝ))).const_mul η)
  have df : Differentiable ℝ (tilt Q η i) := fun t => (d t).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) df.continuous.continuousOn df.differentiableOn
  intro t ht
  rw [(d t).deriv]
  linarith [hb t (interior_subset ht)]

theorem Control.single (h : Control b U P δ η K L ε) (hx : -1 ≤ x) (hy : y ≤ 1)
    (hlt : x < y) (he : EqOn b U (Icc x y) ∨ ∃ c, EqOn b (fun _ => c) (Icc x y)) (i : ℕ) :
    ∃ Q, Allowed P δ K Q ∧ MonotoneOn (tilt Q η i) (Icc (cut δ x) (cut δ y)) ∧
      ∀ t ∈ Icc (cut δ x) (cut δ y), |Q t - b t| ≤ η := by
  have near (t) (ht : t ∈ Icc (cut δ x) (cut δ y)) :
      t ∈ Icc (-1:ℝ) 1 ∧ ∃ u ∈ Icc x y, u ∈ Icc (-1:ℝ) 1 ∧ |t-u| ≤ δ := by
    have ht' : t ≤ y := ht.2.trans (cut_bound h.pos y).1
    have ht₁ : -1 ≤ t := h.left ▸ (cut_mono h.pos hx).trans ht.1
    have h₂ := (cut_bound h.pos x).2
    refine ⟨⟨ht₁,ht'.trans hy⟩,max x t,⟨le_max_left _ _,max_le hlt.le ht'⟩,
      ⟨hx.trans (le_max_left _ _),(max_le hlt.le ht').trans hy⟩,?_⟩
    have ht₂ := ht.1
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))]
    have hp := h.pos
    rcases le_total t x with e|e
    · rw [max_eq_left e]; linarith
    rw [max_eq_right e]; linarith
  have hL := h.nn
  have hδ := h.pos
  have hl : 0 ≤ L*δ := mul_nonneg hL hδ.le
  have heps : 0 ≤ ε := (abs_nonneg _).trans (h.approx 0 (by simp)).1
  have hη := h.budget
  rcases he with e|⟨c,e⟩
  · have hm := (h.mono.monotoneOn (Icc x y)).congr e
    refine ⟨P,.inl rfl,tilt_mono h.diffP i ?_,?_⟩
    · intro t ht
      obtain ⟨ht',u,hu,hu',hnear⟩ := near t ht
      have hu0 : 0 ≤ deriv U u := by
        rw [←(h.diff u).derivWithin (uniqueDiffOn_Icc hlt u hu)]
        exact hm.derivWithin_nonneg
      have h₁ := (h.lipU' t ht' u hu').trans (mul_le_mul_of_nonneg_left hnear hL)
      linarith [(abs_le.mp h₁).1,(abs_le.mp (h.approx t ht').2).2]
    intro t ht
    obtain ⟨ht',u,hu,hu',hnear⟩ := near t ht
    have h₁ := (h.lipU t ht' u hu').trans (mul_le_mul_of_nonneg_left hnear hL)
    have h₂ := (h.lip t ht' u hu').trans (mul_le_mul_of_nonneg_left hnear hL)
    rw [e hu] at h₂
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp (h.approx t ht').1]
  have hb := h.bound x ⟨hx,hlt.le.trans hy⟩
  rw [e (left_mem_Icc.mpr hlt.le)] at hb
  have hc := cut_bound h.pos c
  have hc' : |cut δ c| ≤ K := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self c,neg_le_abs c,hc.1,hc.2]
  refine ⟨fun _ => cut δ c,.inr ⟨_,cut_grid δ c,hc',rfl⟩,?_,?_⟩
  · exact tilt_mono (by fun_prop) i (by intros; simp; linarith)
  intro t ht
  obtain ⟨ht',u,hu,hu',hnear⟩ := near t ht
  have h₂ := (h.lip t ht' u hu').trans (mul_le_mul_of_nonneg_left hnear hL)
  rw [e hu] at h₂
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₂,hc.1,hc.2]

end Witsenhausen.Grid

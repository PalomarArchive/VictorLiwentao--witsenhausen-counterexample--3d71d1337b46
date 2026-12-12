module
public import SolvedProblems.WitsenhausenProgram

/-! Traverse a rational partition and integrate a polynomial expression
on each piece. No continuity across the cuts is assumed. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

def Gives (u : ℝ → ℝ) (l r q : ℝ) : Prop :=
  IntervalIntegrable u volume l r ∧ q = ∫ t in l..r, u t

theorem Gives.congr {u v : ℝ → ℝ} {l r q : ℝ} (h : Gives u l r q) (hle : l ≤ r)
    (he : ∀ t ∈ Ioo l r, u t = v t) : Gives v l r q := by
  have e : u =ᵐ[volume.restrict (uIoc l r)] v := by
    rw [uIoc_of_le hle]
    have h' : ∀ᵐ t ∂volume, t ≠ r := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h',ae_restrict_mem measurableSet_Ioc] with t hn ht
    exact he t ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩
  exact ⟨h.1.congr_ae e,h.2.trans (intervalIntegral.integral_congr_ae_restrict e)⟩

theorem Gives.join {u : ℝ → ℝ} {l c r x y : ℝ} (h : Gives u l c x) (k : Gives u c r y) :
    Gives u l r (x+y) := by
  exact ⟨h.1.trans k.1,by rw [h.2,k.2,intervalIntegral.integral_add_adjacent_intervals h.1 k.1]⟩

variable {A : Type} [Ops A]

def scan (f : Uni → List A) : Pieces → ℚ → ℚ → A
  | .leaf p, l, r => integrate (f p) l r
  | .branch c a b, l, r => plus (scan f a l c) (scan f b c r)

theorem scan_eq (v : A → ℝ) [Sound v] (f : Uni → List A) (G : ℝ → ℝ → ℝ)
    (hf : ∀ q t, val v t (f q) = G t (val real t q))
    {p : Pieces} {l r : ℚ} (hp : p.Ordered l r) :
    Gives (fun t => G t (p.read t)) l r (v (scan f p l r)) := by
  induction p generalizing l r with
  | leaf q =>
    simp only [Pieces.read,scan,←hf]
    exact ⟨(cont v (f q)).intervalIntegrable _ _,val_integrate v _ _ _⟩
  | branch c a b ih jh =>
    rw [Pieces.Ordered] at hp
    simp only [scan,Sound.sum]
    apply Gives.join (c := c)
    · apply (ih hp.1).congr hp.1.lt.le
      intro t ht
      rw [Pieces.read,ite_eq_left ht.2]
    apply (jh hp.2).congr hp.2.lt.le
    intro t ht
    rw [Pieces.read,ite_eq_right ht.1.not_gt]

open Grid

def action (B n : ℕ) (p : Pieces) (f : Uni → List A) : A :=
  scan f p (-(rNat B n : ℚ)) (rNat B n)

theorem action_eq {B n : ℕ} {p : Pieces} (hp : p.Ordered (-radius B n) (radius B n))
    (v : A → ℝ) [Sound v] (f : Uni → List A) (G : ℝ → ℝ → ℝ)
    (hf : ∀ q t, val v t (f q) = G t (val real t q)) :
    v (action B n p f) = ∫ t in Icc (-radius B n) (radius B n), G t (p.read t) := by
  have he := (scan_eq v f G hf (p := p) (l := -(rNat B n:ℚ)) (r := rNat B n)
    (by simpa [rNat_eq] using hp)).2
  rw [Rat.cast_neg,Rat.cast_natCast,rNat_eq,intervalIntegral.integral_of_le hp.lt.le,
    ←integral_Icc_eq_integral_Ioc] at he
  exact he

end Witsenhausen.Score.Exact

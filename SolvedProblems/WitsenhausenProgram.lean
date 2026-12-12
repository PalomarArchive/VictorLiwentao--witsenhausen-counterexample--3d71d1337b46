module
public import SolvedProblems.WitsenhausenCalculus

/-! Finite inputs for the scoring algorithm. Cuts and polynomial
coefficients are rational. The argument of each piece is t in the
action window, with the rescaling by R already incorporated. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

open Grid
abbrev Uni := List ℚ
abbrev BiPoly := List Uni

inductive Pieces where
  | leaf : Uni → Pieces
  | branch : ℚ → Pieces → Pieces → Pieces

namespace Pieces

noncomputable def read : Pieces → ℝ → ℝ
  | leaf q, t => val real t q
  | branch c a b, t => if t < c then read a t else read b t

def Ordered : Pieces → ℝ → ℝ → Prop
  | leaf _, l, r => l < r
  | branch c a b, l, r => a.Ordered l c ∧ b.Ordered c r

theorem Ordered.lt {p : Pieces} {l r : ℝ} (h : p.Ordered l r) : l < r := by
  induction p generalizing l r with
  | leaf => exact h
  | branch c a b ih jh =>
    rw [Ordered] at h
    exact (ih h.1).trans (jh h.2)

theorem represent {f : ℝ → ℝ} (h : Poly f) : ∃ q : Uni, ∀ t, val real t q = f t := by
  induction h with
  | @term c hc k =>
    obtain ⟨u,rfl⟩ := hc
    exact ⟨times (lit u) (power variableX k),fun t => by simp [val_X]⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨plus a b,fun t => by simp [ha,hb]⟩

theorem of_word {R δ η K x y : ℝ} {i k : ℕ} {P A : ℝ → ℝ}
    (hR : 0 < R) (hr : RatVal R) (hδ : RatVal δ) (hη : RatVal η)
    (hp : Poly P) (w : Word P δ η K i k x y A) :
    ∃ p : Pieces, p.Ordered (R*x) (R*y) ∧ p.read = fun t => A (t/R) := by
  induction w with
  | @single x y Q i _ _ hxy hq =>
    have hQ : Poly Q := by
      rcases hq with rfl|⟨_,hc,_,rfl⟩
      · exact hp
      exact Poly.const (rat_grid hδ hc)
    have hu : Poly (tilt Q η (i+1)) :=
      hQ.add ((Poly.const hη).mul (Poly.var.add
        (Poly.const ((show RatVal 4 from ⟨4,by norm_num⟩).mul (RatVal.nat _)))))
    obtain ⟨q,hq⟩ := represent (hu.comp (Poly.var.div hr))
    exact ⟨leaf q,mul_lt_mul_of_pos_left hxy hR,funext hq⟩
  | @join i j l x y z A C left right ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    obtain ⟨c,hc⟩ := hr.mul (rat_grid hδ (shape left).2.2.1)
    refine ⟨branch c a b,?_,?_⟩
    · rw [Ordered,←hc]
      exact ⟨ha,hb⟩
    funext t
    simp only [read,ea,eb,splice,div_lt_iff₀' hR,hc]

theorem of_admissible {B n : ℕ} {a : ℝ → ℝ} (hr : 0 < radius B n) (ha : Admissible B n a) :
    ∃ p : Pieces, p.Ordered (-radius B n) (radius B n) ∧ p.read = a := by
  obtain ⟨u,hu,_,_,p,hw,rfl,_,_⟩ := ha
  have hδ : RatVal (mesh B n) := (rat_tau B n).pow _
  have hp : Poly (realPoly (D B n+1) u) :=
    Poly.sum _ (F := fun j t => u j*t^j) (fun j _ => Poly.term (rat_grid hδ (hu j).1) _)
  simpa only [mul_neg_one,mul_one] using of_word hr (rat_radius B n) hδ ((rat_tau B n).pow _) hp hw

/-- Evaluate the threshold at a rational argument using the same cut
convention as in the formal statement. -/
def run : Pieces → ℚ → ℚ
  | leaf q, t => plug t q
  | branch c a b, t => if t < c then run a t else run b t

theorem run_eq (p : Pieces) (t : ℚ) : (p.run t:ℝ) = p.read t := by
  induction p with
  | leaf q => exact val_plug real q t
  | branch c a b ih jh => simp [run,read,apply_ite Rat.cast,ih,jh]

end Pieces
end Witsenhausen.Score.Exact

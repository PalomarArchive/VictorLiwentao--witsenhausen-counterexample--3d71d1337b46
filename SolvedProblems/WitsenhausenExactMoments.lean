module
public import SolvedProblems.WitsenhausenExactTaylor

/-! Form the rational polynomials P₀(z), P₁(z) by exact integration
in t, keeping z as the coefficient variable. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

open Grid
variable {B n : ℕ} {p : Pieces}

def shift : BiPoly := minus [variableX] variableX

def endpoint (B n : ℕ) : Uni :=
  subst (plus variableX (lit (rNat B n))) (kernelQ (width B n))

def massQ (B n : ℕ) (c : ℚ) (p : Pieces) : Uni :=
  let W := width B n
  let w : BiPoly := times (lit (-1)) (subst shift (diff (kernelQ W)))
  plus (endpoint B n) (action B n p (fun q => times w (tail W c q)))

def firstQ (B n : ℕ) (c : ℚ) (p : Pieces) : Uni :=
  let W := width B n
  let w := minus (subst shift (kernelQ W)) (times variableX (subst shift (diff (kernelQ W))))
  plus (times (lit (-(rNat B n:ℚ))) (endpoint B n))
    (action B n p (fun q => times w (tail W c q)))

theorem shift_eq (t z : ℝ) : val (val real z) t shift = z-t := by
  simp [shift,val,variableX]

theorem endpoint_eq (B n : ℕ) (z : ℝ) :
    val real z (endpoint B n) = series (width B n) (z - -radius B n) := by
  simp [endpoint,kernelQ_eq,val_X,rNat_eq]

theorem massQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c : ℚ) (z : ℝ) :
    val real z (massQ B n c p) = massPoly B n c p.read z := by
  simp only [massQ,Sound.sum,endpoint_eq,massPoly,pZero,substitute]
  congr 1
  apply action_eq hp (val real z) _ (fun t a =>
    -deriv (series (width B n)) (z-t) * (1-Phi (width B n) c a))
  intro q t
  simp [shift_eq,diff_eq,val_tail]

theorem firstQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c : ℚ) (z : ℝ) :
    val real z (firstQ B n c p) = firstPoly B n c p.read z := by
  simp only [firstQ,Sound.sum,Sound.prod,Sound.literal,Rat.cast_neg,Rat.cast_natCast,
    rNat_eq,endpoint_eq,firstPoly,pOne,substitute]
  congr 1
  apply action_eq hp (val real z) _ (fun t a =>
    (series (width B n) (z-t) - t*deriv (series (width B n)) (z-t)) *
      (1-Phi (width B n) c a))
  intro q t
  simp [shift_eq,diff_eq,val_tail,kernelQ_eq,val_X]

def limitQ (B n : ℕ) := rNat B n + 16*height B n

theorem limitQ_eq (B n : ℕ) : (limitQ B n : ℝ) = scoreRadius B n := by
  simp [limitQ,rNat_eq,scoreRadius]

def decoderQ (B n : ℕ) (c : ℚ) (p : Pieces) (z : ℚ) : ℚ :=
  if |z| ≤ (limitQ B n:ℚ) then plug z (firstQ B n c p) / plug z (massQ B n c p) else 0

end Witsenhausen.Score.Exact

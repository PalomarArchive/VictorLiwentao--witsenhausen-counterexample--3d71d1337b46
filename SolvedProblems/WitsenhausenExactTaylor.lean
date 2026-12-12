module
public import SolvedProblems.WitsenhausenScan

/-! Construct the three Taylor polynomials used by the rational
calculation, along with the kernel derivative. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

def kernelQ (W : ℕ) : Uni :=
  let u : Uni := divide (power variableX 2) (-2)
  total (fun j => divide (power u j) j.factorial) (ell W + 1)

def densityQ (W : ℕ) (c : ℚ) : Uni := times (lit c) (kernelQ W)

def cdfQ (W : ℕ) (c : ℚ) : Uni := plus (lit (1/2)) (primitive (densityQ W c))

theorem kernelQ_eq (W : ℕ) (t : ℝ) : val real t (kernelQ W) = series W t := by
  simp [kernelQ,val_X,series,div_neg_eq_neg_div,neg_div]

theorem diff_eq (W : ℕ) (t : ℝ) : val real t (diff (kernelQ W)) = deriv (series W) t := by
  have h := hasDeriv real (kernelQ W) t
  simp only [kernelQ_eq] at h
  exact h.deriv.symm

theorem densityQ_eq (W : ℕ) (c : ℚ) (t : ℝ) : val real t (densityQ W c) = phi W c t := by
  simp [densityQ,kernelQ_eq,phi]

theorem cdfQ_eq (W : ℕ) (c : ℚ) (t : ℝ) : val real t (cdfQ W c) = Phi W c t := by
  simp [cdfQ,val_primitive,densityQ_eq,Phi]

variable {A : Type} [Ops A]

def tail (W : ℕ) (c : ℚ) (q : Uni) : List A :=
  minus (lit 1) (subst (subst variableX q) (cdfQ W c))

theorem val_tail (v : A → ℝ) [Sound v] (W : ℕ) (c : ℚ) (q : Uni) (t : ℝ) :
    val v t (tail W c q) = 1 - Phi W c (val real t q) := by
  simp [tail,val_X,cdfQ_eq]

open Grid
variable {B n : ℕ} {p : Pieces}

def secondQ (B n : ℕ) (c : ℚ) (p : Pieces) : ℚ :=
  (-(rNat B n:ℚ))^2 + action B n p (fun q =>
    times (times (lit 2) variableX) (tail (width B n) c q))

def crossQ (B n : ℕ) (c : ℚ) (p : Pieces) : ℚ :=
  action B n p (fun q => subst q (densityQ (width B n) c))

theorem secondQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c : ℚ) :
    (secondQ B n c p:ℝ) = second (width B n) (radius B n) c p.read := by
  rw [secondQ,Rat.cast_add,Rat.cast_pow,Rat.cast_neg,Rat.cast_natCast,rNat_eq,second,substitute]
  congr 1
  exact action_eq hp real _ (fun t a => 2*t*(1-Phi (width B n) c a))
    (fun q t => by simp [val_tail,val_X])

theorem crossQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c : ℚ) :
    (crossQ B n c p:ℝ) = cross (width B n) (radius B n) c p.read :=
  action_eq hp real (fun q => subst q (densityQ (width B n) c))
    (fun _ a => phi (width B n) c a) (fun q t => by simp [densityQ_eq])

end Witsenhausen.Score.Exact

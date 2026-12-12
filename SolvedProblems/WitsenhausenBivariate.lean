module
public import SolvedProblems.WitsenhausenPieceIntegral

/-! The mass and first moment approximants are rational polynomials in z.
Separate the two variables before integrating in the action coordinate. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid

inductive Bi : (ℝ → ℝ → ℝ) → Prop where
  | tensor {f g} (hf : Poly f) (hg : Poly g) : Bi (fun z t => f z*g t)
  | add {F G} (hf : Bi F) (hg : Bi G) : Bi (fun z t => F z t+G z t)

namespace Bi
variable {F G : ℝ → ℝ → ℝ}

theorem mul (h : Bi F) (k : Bi G) : Bi (fun z t => F z t*G z t) := by
  induction h with
  | tensor hf hg =>
    induction k with
    | tensor hp hq =>
      convert Bi.tensor (hf.mul hp) (hg.mul hq) using 1
      funext z t
      ring
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh

theorem z {p} (h : Poly p) : Bi (fun z _ => p z) := by
  simpa using Bi.tensor h (Poly.const RatVal.one)

theorem t {p} (h : Poly p) : Bi (fun _ t => p t) := by
  simpa using Bi.tensor (Poly.const RatVal.one) h

theorem neg (h : Bi F) : Bi (fun z t => -F z t) := by
  simpa using (z (Poly.const RatVal.one.neg)).mul h

theorem sub (h : Bi F) (k : Bi G) : Bi (fun z t => F z t-G z t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : Bi F) (n : ℕ) : Bi (fun z t => F z t ^ n) := by
  induction n with
  | zero => simpa using z (Poly.const RatVal.one)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem shift {p} (hp : Poly p) : Bi (fun z t => p (z-t)) := by
  induction hp with
  | term h n => exact (z (Poly.const h)).mul (((z Poly.var).sub (t Poly.var)).pow n)
  | add _ _ ih jh => exact ih.add jh

theorem at_const (h : Bi F) {x : ℝ} (hx : RatVal x) : Poly (fun z => F z x) := by
  induction h with
  | tensor hf hg => exact hf.mul (Poly.const (hg.eval hx))
  | add _ _ ih jh => exact ih.add jh

theorem weighted {B n W : ℕ} {a : ℝ → ℝ} {c : ℝ}
    (h : Bi F) (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    (∀ z, IntegrableOn (fun t => F z t*(1-Phi W c (a t))) (window B n)) ∧
      Poly (fun z => ∫ t in window B n, F z t*(1-Phi W c (a t))) := by
  induction h with
  | @tensor f g hf hg =>
    obtain ⟨hi,hq⟩ := admissible_integral hr ha (fun t y => g t*(1-Phi W c y))
      (fun _ hp => hg.mul ((Poly.const RatVal.one).sub ((poly_Phi W hc).comp hp)))
    constructor
    · intro z
      simp only [mul_assoc]
      exact hi.const_mul (f z)
    simp only [mul_assoc,integral_const_mul]
    exact hf.mul (Poly.const hq)
  | @add F G _ _ ih jh =>
    constructor
    · intro z
      simp only [add_mul]
      exact (ih.1 z).add (jh.1 z)
    convert ih.2.add jh.2 using 1
    funext z
    simp only [add_mul]
    exact integral_add (ih.1 z) (jh.1 z)

end Bi

variable {B n W : ℕ} {a : ℝ → ℝ} {c : ℝ}

theorem poly_substitute {F G : ℝ → ℝ → ℝ} (hf : Bi F) (hg : Bi G)
    (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    Poly (fun z => substitute W (radius B n) c a (F z) (G z)) :=
  (hf.at_const (rat_radius B n).neg).add (hg.weighted (W := W) hr ha hc).2

theorem poly_mass (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    Poly (massPoly B n c a) := by
  unfold massPoly pZero
  exact poly_substitute (W := width B n) (Bi.shift (poly_series (width B n)))
    (Bi.shift (poly_series (width B n)).deriv_poly).neg hr ha hc

theorem poly_first (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    Poly (firstPoly B n c a) := by
  unfold firstPoly pOne
  exact poly_substitute (W := width B n) ((Bi.t Poly.var).mul (Bi.shift (poly_series (width B n))))
    ((Bi.shift (poly_series (width B n))).sub
      ((Bi.t Poly.var).mul (Bi.shift (poly_series (width B n)).deriv_poly)))
    hr ha hc

theorem rat_second (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    RatVal (second W (radius B n) c a) :=
  ((rat_radius B n).neg.pow 2).add (admissible_integral hr ha
    (fun t y => 2*t*(1-Phi W c y)) (fun _ hp =>
      ((Poly.const RatVal.two).mul Poly.var).mul
        ((Poly.const RatVal.one).sub ((poly_Phi W hc).comp hp)))).2

theorem rat_cross (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    RatVal (cross W (radius B n) c a) :=
  (admissible_integral hr ha (fun _ y => phi W c y) (fun _ hp => (poly_phi W hc).comp hp)).2

end Witsenhausen.Score

module
public import SolvedProblems.WitsenhausenRational

/-! Rational integration on a word, including its right-continuous cuts. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid

theorem rat_grid {δ x : ℝ} (hd : RatVal δ) (hx : OnGrid δ x) : RatVal x := by
  obtain ⟨m,rfl⟩ := hx
  exact hd.mul (RatVal.int _)

theorem rat_tau (B n : ℕ) : RatVal (tau B n) := ⟨tauQ B n,rfl⟩
theorem rat_radius (B n : ℕ) : RatVal (radius B n) := ⟨rNat B n,by simp [rNat_eq]⟩

theorem poly_series (W : ℕ) : Poly (series W) :=
  Poly.sum (Finset.range (ell W+1)) (F := fun (j : ℕ) x => (-x^2/2)^j/(j.factorial:ℝ))
    (fun j _ => ((((Poly.var.pow 2).neg.div RatVal.two).pow j).div (RatVal.nat _)))

theorem poly_phi (W : ℕ) {c : ℝ} (hc : RatVal c) : Poly (phi W c) :=
  (Poly.const hc).mul (poly_series W)

theorem poly_Phi (W : ℕ) {c : ℝ} (hc : RatVal c) : Poly (Phi W c) :=
  (Poly.const (RatVal.one.div RatVal.two)).add (poly_phi W hc).primitive

def RatInt (u : ℝ → ℝ) (x y : ℝ) : Prop :=
  IntervalIntegrable u volume x y ∧ RatVal (∫ t in x..y, u t)

theorem RatInt.congr {u v : ℝ → ℝ} {x y : ℝ} (h : RatInt u x y) (hle : x ≤ y)
    (he : ∀ t ∈ Ioo x y, u t = v t) : RatInt v x y := by
  have e : u =ᵐ[volume.restrict (uIoc x y)] v := by
    rw [uIoc_of_le hle]
    have h' : ∀ᵐ t ∂volume, t ≠ y := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h',ae_restrict_mem measurableSet_Ioc] with t hn ht
    exact he t ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩
  exact ⟨h.1.congr_ae e,by rw [←intervalIntegral.integral_congr_ae_restrict e]; exact h.2⟩

theorem RatInt.join {u : ℝ → ℝ} {x y z : ℝ} (h : RatInt u x y) (g : RatInt u y z) :
    RatInt u x z := by
  refine ⟨h.1.trans g.1,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals h.1 g.1]
  exact h.2.add g.2

variable {R δ η K x y : ℝ} {i k : ℕ} {P A : ℝ → ℝ}

theorem rat_word (hR : 0 < R) (hr : RatVal R) (hδ : RatVal δ) (hη : RatVal η)
    (hp : Poly P) (w : Word P δ η K i k x y A)
    (G : ℝ → ℝ → ℝ) (hG : ∀ p, Poly p → Poly (fun t => G t (p t))) :
    RatInt (fun t => G t (A (t/R))) (R*x) (R*y) := by
  induction w with
  | @single x y Q i hx hy _ hq =>
    have hQ : Poly Q := by
      rcases hq with rfl|⟨c,hc,_,rfl⟩
      · exact hp
      exact Poly.const (rat_grid hδ hc)
    have hu : Poly (tilt Q η (i+1)) :=
      hQ.add ((Poly.const hη).mul (Poly.var.add
        (Poly.const ((show RatVal 4 from ⟨4,by norm_num⟩).mul (RatVal.nat _)))))
    have hg := hG _ (hu.comp (Poly.var.div hr))
    exact ⟨hg.diff.continuous.intervalIntegrable _ _,
      hg.integral (hr.mul (rat_grid hδ hx)) (hr.mul (rat_grid hδ hy))⟩
  | @join i j l x y z A C left right ih jh =>
    apply RatInt.join (y := R*y)
    · apply ih.congr (mul_le_mul_of_nonneg_left (shape left).1.le hR.le)
      intro t ht
      rw [splice,ite_eq_left ((div_lt_iff₀' hR).mpr ht.2)]
    apply jh.congr (mul_le_mul_of_nonneg_left (shape right).1.le hR.le)
    intro t ht
    rw [splice,ite_eq_right (not_lt.mpr ((le_div_iff₀' hR).mpr ht.1.le))]

variable {B n : ℕ} {a : ℝ → ℝ}

theorem admissible_integral (hr : 0 < radius B n) (ha : Admissible B n a)
    (G : ℝ → ℝ → ℝ) (hG : ∀ p, Poly p → Poly (fun t => G t (p t))) :
    IntegrableOn (fun t => G t (a t)) (Icc (-radius B n) (radius B n)) ∧
    RatVal (∫ t in Icc (-radius B n) (radius B n), G t (a t)) := by
  obtain ⟨u,hu,_,_,p,hw,rfl,_,_⟩ := ha
  have hδ : RatVal (mesh B n) := (rat_tau B n).pow _
  have hp : Poly (realPoly (D B n+1) u) :=
    Poly.sum _ (F := fun j t => u j*t^j) (fun j _ => Poly.term (rat_grid hδ (hu j).1) _)
  have e := rat_word hr (rat_radius B n) hδ ((rat_tau B n).pow _) hp hw G hG
  have hle : -radius B n ≤ radius B n := by linarith
  rw [mul_neg_one,mul_one,RatInt,intervalIntegrable_iff_integrableOn_Icc_of_le hle,
    intervalIntegral.integral_of_le hle,← integral_Icc_eq_integral_Ioc] at e
  exact e

end Witsenhausen.Score

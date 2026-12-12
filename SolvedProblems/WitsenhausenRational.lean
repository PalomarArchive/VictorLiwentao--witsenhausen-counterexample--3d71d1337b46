module
public import SolvedProblems.WitsenhausenScoring

/-! Closure of rational polynomials under composition, differentiation and
definite integration. All identities use real evaluation. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

def RatVal (x : ℝ) : Prop := ∃ q : ℚ, x = q

namespace RatVal
variable {x y : ℝ}

theorem nat (n : ℕ) : RatVal n := ⟨n,by simp⟩
theorem int (n : ℤ) : RatVal n := ⟨n,by simp⟩
theorem zero : RatVal 0 := ⟨0,by simp⟩
theorem one : RatVal 1 := ⟨1,by simp⟩
theorem two : RatVal 2 := ⟨2,by simp⟩

theorem neg (h : RatVal x) : RatVal (-x) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨-q,by simp⟩
theorem add (h : RatVal x) (g : RatVal y) : RatVal (x+y) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := g
  exact ⟨q+r,by simp⟩
theorem sub (h : RatVal x) (g : RatVal y) : RatVal (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg
theorem mul (h : RatVal x) (g : RatVal y) : RatVal (x*y) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := g
  exact ⟨q*r,by simp⟩
theorem div (h : RatVal x) (g : RatVal y) : RatVal (x/y) := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨r,rfl⟩ := g
  exact ⟨q/r,by simp⟩
theorem pow (h : RatVal x) (n : ℕ) : RatVal (x^n) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q^n,by simp⟩

end RatVal

inductive Poly : (ℝ → ℝ) → Prop where
  | term {q : ℝ} (hq : RatVal q) (n : ℕ) : Poly (fun x => q * x^n)
  | add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x)

namespace Poly
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem const (h : RatVal x) : Poly (fun _ => x) := by simpa using term h 0
theorem var : Poly (fun t => t) := by simpa using term RatVal.one 1

theorem mul (h : Poly f) (k : Poly g) : Poly (fun t => f t*g t) := by
  induction h with
  | @term q hq n =>
    induction k with
    | @term r hr m =>
      convert term (hq.mul hr) (n+m) using 1
      funext
      rw [pow_add]
      ring
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh

theorem neg (h : Poly f) : Poly (fun t => -f t) := by
  simpa using (const RatVal.one.neg).mul h

theorem sub (h : Poly f) (k : Poly g) : Poly (fun t => f t-g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem div (h : Poly f) (k : RatVal x) : Poly (fun t => f t/x) := by
  simpa only [one_div,div_eq_mul_inv,one_mul] using h.mul (const (RatVal.one.div k))

theorem pow (h : Poly f) (n : ℕ) : Poly (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using const RatVal.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Poly (F i)) :
    Poly (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const RatVal.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem comp (h : Poly f) (k : Poly g) : Poly (fun t => f (g t)) := by
  induction h with
  | term h n => exact (const h).mul (k.pow n)
  | add _ _ ih jh => exact ih.add jh

theorem eval (h : Poly f) (k : RatVal x) : RatVal (f x) := by
  induction h with
  | term h n => exact h.mul (k.pow n)
  | add _ _ ih jh => exact ih.add jh

theorem diff (h : Poly f) : Differentiable ℝ f := by
  induction h with
  | term => fun_prop
  | add _ _ ih jh => exact ih.add jh

theorem deriv_poly (h : Poly f) : Poly (deriv f) := by
  induction h with
  | @term q hq n =>
    have he : deriv (fun x : ℝ => q*x^n) = fun x => q*((n:ℝ)*x^(n-1)) := by
      funext x
      simp
    rw [he]
    exact (const hq).mul (term (RatVal.nat _) _)
  | @add f g hf hg ih jh =>
    rw [show deriv (fun t => f t+g t) = fun t => deriv f t+deriv g t from
      funext fun t => deriv_add (hf.diff t) (hg.diff t)]
    exact ih.add jh

theorem primitive (h : Poly f) : Poly (fun t => ∫ x in (0:ℝ)..t, f x) := by
  induction h with
  | @term q hq n =>
    have he (t : ℝ) : (∫ x in (0:ℝ)..t, q*x^n) = (q/((n:ℝ)+1))*t^(n+1) := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
      rw [zero_pow (by omega),sub_zero]
      ring
    simp_rw [he]
    exact term (hq.div ((RatVal.nat _).add RatVal.one)) _
  | @add f g hf hg ih jh =>
    have he (t : ℝ) := intervalIntegral.integral_add
      (hf.diff.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.diff.continuous.intervalIntegrable (μ := volume) 0 t)
    simp_rw [he]
    exact ih.add jh

theorem integral (h : Poly f) (hx : RatVal x) (hy : RatVal y) :
    RatVal (∫ t in x..y, f t) := by
  have e := intervalIntegral.integral_add_adjacent_intervals
    (h.diff.continuous.intervalIntegrable (μ := volume) 0 x)
    (h.diff.continuous.intervalIntegrable (μ := volume) x y)
  rw [eq_sub_of_add_eq' e]
  exact (h.primitive.eval hy).sub (h.primitive.eval hx)

end Poly

end Witsenhausen.Score

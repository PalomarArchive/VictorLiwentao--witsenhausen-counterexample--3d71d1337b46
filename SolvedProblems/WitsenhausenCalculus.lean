module
public import SolvedProblems.WitsenhausenDense

/-! Exact formal differentiation and definite integration of coefficient
lists, with correctness relative to the Mathlib real integral. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

variable {A : Type} [Ops A]

def diff : List A → List A
  | [] => []
  | _::p => add p (lit 0 :: diff p)

def scaled (k : ℕ) : List A → List A
  | [] => []
  | c::p => divide c (k+1) :: scaled (k+1) p

def primitive (p : List A) := lit 0 :: scaled 0 p

def plug (x : ℚ) : List A → A
  | [] => lit 0
  | c::p => plus c (times (lit x) (plug x p))

def integrate (p : List A) (l r : ℚ) :=
  minus (plug r (primitive p)) (plug l (primitive p))

variable (v : A → ℝ) [Sound v]

theorem hasDeriv (p : List A) (x : ℝ) :
    HasDerivAt (fun t => val v t p) (val v x (diff p)) x := by
  induction p with
  | nil => simpa [val,diff] using hasDerivAt_const x (0:ℝ)
  | cons c p ih =>
    simpa [diff,val_add,val] using ((hasDerivAt_id' x).mul ih).const_add (v c)

theorem cont (p : List A) : Continuous (fun t => val v t p) :=
  continuous_iff_continuousAt.mpr fun t => (hasDeriv v p t).continuousAt

theorem val_scaled (p : List A) (k : ℕ) (x : ℝ) :
    x^(k+1) * val v x (scaled k p) = ∫ t in (0:ℝ)..x, t^k * val v t p := by
  induction p generalizing k with
  | nil => simp [scaled,val]
  | cons c p ih =>
    have h (t : ℝ) : t^k * val v t (c::p) = v c*t^k + t^(k+1)*val v t p := by
      rw [val,pow_succ]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_add ((show Continuous (fun t : ℝ => v c*t^k) by fun_prop).intervalIntegrable _ _) ((show Continuous (fun t : ℝ => t^(k+1)*val v t p) from (continuous_id.pow (k+1)).mul (cont v p)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega),sub_zero,←ih]
    simp [scaled,val]
    ring

theorem val_primitive (p : List A) (x : ℝ) :
    val v x (primitive p) = ∫ t in (0:ℝ)..x, val v t p := by
  simpa [primitive,val] using val_scaled v p 0 x

theorem val_plug (p : List A) (q : ℚ) :
    v (plug q p) = val v q p := by
  induction p with
  | nil => simp [plug,val]
  | cons c p ih => simp [plug,val,ih]

theorem val_integrate (p : List A) (l r : ℚ) :
    v (integrate p l r) = ∫ t in (l:ℝ)..(r:ℝ), val v t p := by
  simp only [integrate,val_sub,val_plug,val_primitive]
  exact (sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    ((cont v p).intervalIntegrable (μ := volume) 0 l)
    ((cont v p).intervalIntegrable _ _)).symm)

end Witsenhausen.Score.Exact

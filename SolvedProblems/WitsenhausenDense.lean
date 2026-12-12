module
public import SolvedProblems.WitsenhausenInputs

/-! Computable dense polynomials. The same routines handle the two
variables z and t by using lists of lists of rationals. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

class Ops (A : Type) where
  lit : ℚ → A
  plus : A → A → A
  times : A → A → A
export Ops (lit plus times)

instance : Ops ℚ := ⟨id,(· + ·),(· * ·)⟩

variable {A : Type} [Ops A]

def add : List A → List A → List A
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => plus a b :: add p q

def mul (q : List A) : List A → List A
  | [] => []
  | [a] => q.map (times a)
  | a::b::p => add (q.map (times a)) (lit 0 :: mul q (b::p))

instance : Ops (List A) := ⟨fun c => [lit c],add,mul⟩

def variableX : List A := [lit 0,lit 1]
def minus (u v : A) := plus u (times (lit (-1)) v)
def divide (u : A) (v : ℚ) := times u (lit v⁻¹)
def power (u : A) : ℕ → A
  | 0 => lit 1
  | k+1 => times (power u k) u

def total (f : ℕ → A) : ℕ → A
  | 0 => lit 0
  | k+1 => plus (total f k) (f k)

def subst (v : A) : List ℚ → A
  | [] => lit 0
  | c::p => plus (lit c) (times v (subst v p))

class Sound (v : A → ℝ) : Prop where
  literal : ∀ c : ℚ, v (lit c) = c
  sum : ∀ a b, v (plus a b) = v a + v b
  prod : ∀ a b, v (times a b) = v a * v b

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod

noncomputable def val (v : A → ℝ) (x : ℝ) : List A → ℝ
  | [] => 0
  | a::p => v a + x * val v x p

noncomputable def real : ℚ → ℝ := fun x => x
instance : Sound real where
  literal _ := rfl
  sum a b := Rat.cast_add a b
  prod a b := Rat.cast_mul a b

variable (v : A → ℝ) [Sound v] (x : ℝ)

theorem val_add (p q : List A) :
    val v x (add p q) = val v x p + val v x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => simp [add,val,ih]; ring

theorem val_scale (a : A) (p : List A) :
    val v x (p.map (times a)) = v a * val v x p := by
  induction p with
  | nil => simp [val]
  | cons b p ih => simp [val,ih]; ring

theorem val_mul (p q : List A) :
    val v x (mul p q) = val v x p * val v x q := by
  induction q with
  | nil => simp [mul,val]
  | cons a q ih =>
    cases q with
    | nil => simp [mul,val_scale,val,mul_comm]
    | cons b q => rw [mul,val_add,val_scale,val,val,ih]; simp; ring

noncomputable instance : Sound (val v x) where
  literal c := by change val v x [lit c] = _; simp [val]
  sum := val_add v x
  prod := val_mul v x

theorem val_X : val v x variableX = x := by simp [variableX,val]

theorem val_sub (u w : A) : v (minus u w) = v u - v w := by simp [minus,sub_eq_add_neg]

theorem val_div (u : A) (w : ℚ) : v (divide u w) = v u / w := by
  simp [divide,div_eq_mul_inv]

theorem val_power (u : A) (k : ℕ) : v (power u k) = v u ^ k := by
  induction k <;> simp_all [power,pow_succ]

theorem val_total (f : ℕ → A) (k : ℕ) :
    v (total f k) = ∑ j ∈ Finset.range k, v (f j) := by
  induction k <;> simp_all [total,Finset.sum_range_succ]

theorem val_subst (u : A) (p : List ℚ) :
    v (subst u p) = val real (v u) p := by
  induction p with
  | nil => simp [subst,val]
  | cons a p ih => simp [subst,ih,val]; rfl

end Witsenhausen.Score.Exact

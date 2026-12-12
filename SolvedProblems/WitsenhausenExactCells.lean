module
public import SolvedProblems.WitsenhausenExactMoments
public import SolvedProblems.WitsenhausenDecoder

/-! Finish the rational calculation by integrating each geometric
polynomial on its own cell. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

open Grid
variable {B n : ℕ} {p : Pieces}

theorem plug_real (p : Uni) (z : ℚ) : ((plug z p:ℚ):ℝ) = val real z p := val_plug real p z

theorem decoderQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c z : ℚ) :
    (decoderQ B n c p z:ℝ) = finiteDecoder B n c p.read z := by
  have hh : |z| ≤ (limitQ B n:ℚ) ↔ |(z:ℝ)| ≤ scoreRadius B n := by
    rw [←limitQ_eq]
    exact_mod_cast Iff.rfl
  simp [decoderQ,finiteDecoder,hh,apply_ite Rat.cast,plug_real,firstQ_eq hp,massQ_eq hp]

def count (B n : ℕ) := 20*limitQ B n*kernelRadius B n

def boundary (B n i : ℕ) : ℚ :=
  -(limitQ B n:ℚ) + 2*limitQ B n/count B n*i

theorem count_eq (B n : ℕ) :
    count B n = cells (scoreRadius B n) (scoreRadius B n+radius B n) := by
  rw [cells,kernelRadius_eq,←limitQ_eq,←Nat.cast_ofNat (n := 20),←Nat.cast_mul,←Nat.cast_mul,
    Nat.ceil_natCast]
  rfl

theorem boundary_eq (B n i : ℕ) :
    (boundary B n i:ℝ) = edge (scoreRadius B n) (scoreRadius B n+radius B n) i := by
  simp [boundary,limitQ_eq,count_eq,edge,step]

/-- Horner evaluation avoids recomputing every power separately. -/
def geom (u : Uni) : ℕ → Uni
  | 0 => lit 0
  | k+1 => plus (lit 1) (times (geom u k) u)

theorem geom_eq (u : Uni) (n : ℕ) (z : ℝ) :
    val real z (geom u n) = ∑ j ∈ Finset.range n, (val real z u)^j := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,Finset.sum_range_succ']
    simp only [Sound.sum,Sound.prod,Sound.literal,ih,Finset.sum_mul,pow_succ,
      pow_zero,Rat.cast_one,add_comm]

def geometricQ (P M : Uni) (d : ℚ) (N : ℕ) : Uni :=
  times (divide (power M 2) d)
    (geom (minus (lit 1) (divide P d)) (N+1))

theorem geometricQ_eq (P M : Uni) (d : ℚ) (N : ℕ) (z : ℝ) :
    val real z (geometricQ P M d N) = geometric (val real z P) (val real z M) d N := by
  simp [geometricQ,geometric,geom_eq]

def cellQ (B n : ℕ) (P M : Uni) (i : ℕ) : ℚ :=
  let l := boundary B n i
  let r := boundary B n (i+1)
  integrate (geometricQ P M (plug l P) (32*height B n^2)) l r

def integralQ (B n : ℕ) (c : ℚ) (p : Pieces) : ℚ :=
  total (cellQ B n (massQ B n c p) (firstQ B n c p)) (count B n)

theorem cellQ_eq (hp : p.Ordered (-radius B n) (radius B n)) (c : ℚ)
    {i : ℕ} (hi : i < count B n) :
    Gives (integrand B n c p.read) (boundary B n i) (boundary B n (i+1))
      (cellQ B n (massQ B n c p) (firstQ B n c p) i) := by
  let P := massQ B n c p
  let M := firstQ B n c p
  let l := boundary B n i
  let r := boundary B n (i+1)
  let q := geometricQ P M (plug l P) (32*height B n^2)
  have hr : 0 < radius B n := by linarith [hp.lt]
  have hz : 0 < scoreRadius B n := by unfold scoreRadius; positivity
  have ht := add_pos hz hr
  have h : Gives (fun z => val real z q) l r (integrate q l r : ℚ) :=
    ⟨(cont real q).intervalIntegrable _ _,val_integrate real q l r⟩
  apply h.congr
  · unfold l r
    rw [boundary_eq,boundary_eq]
    exact ((edge_mono hz ht) (Nat.lt_succ_self i)).le
  intro z he
  rw [count_eq] at hi
  unfold l r at he
  rw [boundary_eq,boundary_eq] at he
  obtain ⟨hz',he'⟩ := interior_cell hz ht hi he
  unfold q l P M
  rw [geometricQ_eq,plug_real,boundary_eq,massQ_eq hp,massQ_eq hp,firstQ_eq hp]
  simp only [integrand,ite_eq_left hz',he']

end Witsenhausen.Score.Exact

module
public import SolvedProblems.WitsenhausenBivariate

/-! Rationality of the geometric integral follows by splitting at the
prescribed cell boundaries. This also handles the truncated last cell. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Score
open Set MeasureTheory ProbabilityTheory Filter Topology

open Grid

def edge (Z T : ℝ) (i : ℕ) := -Z + step Z T*i

theorem edge_last {Z T : ℝ} (hz : 0 < Z) (ht : 0 < T) : edge Z T (cells Z T) = Z := by
  have hp : 0 < (cells Z T:ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil (20*Z*T))
  rw [edge,step,div_mul_cancel₀ _ hp.ne']
  ring

theorem edge_mono {Z T : ℝ} (hz : 0 < Z) (ht : 0 < T) : StrictMono (edge Z T) := by
  intro i j h
  unfold edge
  have := (cell_step hz ht).1
  gcongr

theorem interior_cell {Z T z : ℝ} {i : ℕ} (hz : 0 < Z) (ht : 0 < T)
    (hi : i < cells Z T) (he : z ∈ Ioo (edge Z T i) (edge Z T (i+1))) :
    |z| ≤ Z ∧ leftEnd Z T z = edge Z T i := by
  have hd := (cell_step hz ht).1
  have hlast := (edge_mono hz ht).monotone (Nat.succ_le_of_lt hi)
  rw [edge_last hz ht] at hlast
  have hfirst := (edge_mono hz ht).monotone (Nat.zero_le i)
  simp only [edge,Nat.cast_zero,mul_zero,add_zero] at hfirst
  have hf : ⌊(z+Z)/step Z T⌋ = (i:ℤ) := by
    have hl := he.1
    have hu := he.2
    unfold edge at hl hu
    rw [Int.floor_eq_iff,le_div_iff₀' hd,div_lt_iff₀' hd]
    push_cast at *
    constructor <;> linarith
  constructor
  · exact abs_le.mpr ⟨hfirst.trans he.1.le,he.2.le.trans hlast⟩
  unfold leftEnd
  dsimp only
  rw [hf,Int.cast_natCast]
  unfold edge at *
  rw [min_eq_left]
  push_cast at hlast
  linarith

theorem poly_geometric {P M : ℝ → ℝ} {d : ℝ} (hp : Poly P) (hm : Poly M) (hd : RatVal d)
    (N : ℕ) : Poly (fun z => geometric (P z) (M z) d N) :=
  ((hm.pow 2).div hd).mul (Poly.sum (Finset.range (N+1)) (F := fun j z => (1-P z/d)^j)
    (fun j _ => ((Poly.const RatVal.one).sub (hp.div hd)).pow j))

theorem RatVal.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, RatVal (f i)) :
    RatVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RatVal.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun j hj => h j (by simp [hj]))

variable {B n : ℕ} {a : ℝ → ℝ} {c l s : ℝ}

theorem rat_integrand (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c) :
    RatVal (∫ z, integrand B n c a z) := by
  let Z := scoreRadius B n
  let T := Z + radius B n
  let Q := integrand B n c a
  have hz : 0 < Z := by unfold Z scoreRadius; positivity
  have ht : 0 < T := by unfold T; positivity
  have hzr : RatVal Z :=
    (rat_radius B n).add ((show RatVal 16 from ⟨16,by norm_num⟩).mul (RatVal.nat _))
  have hr' (i : ℕ) : RatVal (edge Z T i) :=
    hzr.neg.add (((RatVal.two.mul hzr).div (RatVal.nat _)).mul (RatVal.nat _))
  have hp := poly_mass hr ha hc
  have hm := poly_first hr ha hc
  have hint (i) (hi : i < cells Z T) : RatInt Q (edge Z T i) (edge Z T (i+1)) := by
    have h := poly_geometric hp hm (hp.eval (hr' i)) (32*height B n^2)
    have h' : RatInt _ (edge Z T i) (edge Z T (i+1)) :=
      ⟨h.diff.continuous.intervalIntegrable _ _,h.integral (hr' _) (hr' _)⟩
    apply h'.congr ((edge_mono hz ht) (Nat.lt_succ_self i)).le
    intro z he
    obtain ⟨h₁,h₂⟩ := interior_cell hz ht hi he
    change _ = if |z| ≤ Z then geometric (massPoly B n c a z) (firstPoly B n c a z)
      (massPoly B n c a (leftEnd Z T z)) (32*height B n^2) else 0
    rw [ite_eq_left h₁,h₂]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := edge Z T) (n := cells Z T) (fun i hi => (hint i hi).1)
  have h0 : edge Z T 0 = -Z := by simp [edge]
  rw [h0,edge_last hz ht,intervalIntegral.integral_of_le (by linarith),
    ←integral_Icc_eq_integral_Ioc] at hsum
  have hout : ∀ z ∉ Icc (-Z) Z, Q z = 0 :=
    fun z he => ite_eq_right (fun hh => he (abs_le.mp hh))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hout,←hsum]
  exact RatVal.sum _ (fun i hi => (hint i (Finset.mem_range.mp hi)).2)

theorem rational_score (hr : 0 < radius B n) (ha : Admissible B n a) (hc : RatVal c)
    (hl : RatVal l) (hs : RatVal s) : RatVal (score B n l s c a) := by
  unfold score combine
  exact ((((RatVal.one.add hl).mul (rat_second hr ha hc)).sub
    (((RatVal.two.mul hl).mul hs).mul (rat_cross hr ha hc))).add
      (hl.mul (hs.pow 2))).sub (hc.mul (rat_integrand hr ha hc))

end Witsenhausen.Score

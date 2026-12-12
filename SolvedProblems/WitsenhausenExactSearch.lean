module
public import SolvedProblems.WitsenhausenExactNormalizer

/-! Rational scoring and minimization given a complete list of the
retained pieces. The algorithm does not take an optimizer, a probability
oracle, a rounding oracle or any proof arguments as input. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open MeasureTheory Set

open Grid
variable {B n : ℕ} {l s : ℚ} {q : Pieces}

def normalization (B n : ℕ) := normalizer (ell (width B n))

def rationalInputs (B : ℕ) (l s : ℚ) : Inputs (l:ℝ) (s:ℝ) B where
  l _ := l
  s _ := s
  c := normalization B
  hl n := by simp only [sub_self,abs_zero]; exact pow_nonneg (tau_pos B n).le _
  hs n := by simp only [sub_self,abs_zero]; exact pow_nonneg (tau_pos B n).le _
  hc n := normalizer_error _

def runScore (B n : ℕ) (l s : ℚ) (q : Pieces) : ℚ :=
  scoreQ B n l s (normalization B n) q

theorem runScore_error (box : ParameterBox (l:ℝ) (s:ℝ) B)
    (hp : q.Ordered (-radius B n) (radius B n)) (ha : Admissible B n q.read) :
    |(runScore B n l s q:ℝ) - risk l s B n q.read| ≤ tau B n^16 :=
  scoreQ_error box (rationalInputs B l s) hp ha

/-- Keep the first word in case of a tie. -/
def best (f : Pieces → ℚ) (a : Pieces) : List Pieces → Pieces × ℚ
  | [] => (a,f a)
  | b::bs =>
    let y := best f b bs
    let v := f a
    if v ≤ y.2 then (a,v) else y

theorem best_spec (f : Pieces → ℚ) (a : Pieces) (bs : List Pieces) :
    let y := best f a bs
    y.1 ∈ a::bs ∧ y.2 = f y.1 ∧ ∀ u ∈ a::bs, y.2 ≤ f u := by
  induction bs generalizing a with
  | nil => simp [best]
  | cons b bs ih =>
    obtain ⟨hm,he,hl⟩ := ih b
    rw [best]
    split
    next h =>
      refine ⟨by simp,rfl,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact le_rfl
      exact h.trans (hl u hu)
    next h =>
      refine ⟨List.mem_cons_of_mem _ hm,he,fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact (lt_of_not_ge h).le
      exact hl u hu

def Complete (B n : ℕ) (ps : List Pieces) : Prop :=
  (∀ q ∈ ps, q.Ordered (-radius B n) (radius B n) ∧ Admissible B n q.read) ∧
    ∀ a, Admissible B n a → ∃ q ∈ ps, q.read = a

def searchQ (B n : ℕ) (l s : ℚ) (a : Pieces) (bs : List Pieces) :=
  best (runScore B n l s) a bs

theorem searchQ_correct (box : ParameterBox (l:ℝ) (s:ℝ) B)
    {a : Pieces} {bs : List Pieces} (hc : Complete B n (a::bs))
    {p : ℕ} (hp : p ≤ (n+1)^2) :
    let y := searchQ B n l s a bs
    y.1 ∈ a::bs ∧ Certified l s B n p y.2 (normalization B n) y.1.read := by
  obtain ⟨d⟩ := catalogue_exists B
  let r := rationalInputs B l s
  let L := d.lists box (scores box r d)
  let y := searchQ B n l s a bs
  obtain ⟨hm,he,hl⟩ := best_spec (runScore B n l s) a bs
  obtain ⟨ho,hv⟩ := hc.1 y.1 hm
  obtain ⟨i,hi,hi'⟩ := (d.exact_list n _).mp hv
  have eq : y.2 = scores box r d n i :=
    he.trans ((listed box r d hi).2 _ ho hi'.symm).1
  have hmin : scores box r d n i = L.v n := by
    refine le_antisymm ?_ (L.v_le hi)
    obtain ⟨j,hj,hj'⟩ := L.attained n
    obtain ⟨q,hq,hr⟩ := hc.2 _ ((d.exact_list n _).mpr ⟨j,hj,rfl⟩)
    have eq' : runScore B n l s q = scores box r d n j :=
      ((listed box r d hj).2 q (hc.1 q hq).1 hr).1
    exact eq.symm.le.trans ((hl q hq).trans_eq (eq'.trans hj'))
  refine ⟨hm,?_⟩
  change Certified l s B n p y.2 (r.c n) y.1.read
  rw [eq,←hi']
  exact certified_minimum box r d hp hi hmin

end Witsenhausen.Score.Exact

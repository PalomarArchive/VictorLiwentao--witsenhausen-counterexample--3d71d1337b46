module
public import SolvedProblems.WitsenhausenTilted

/-! The threshold descriptions in §3. A join uses the right value at the
cut. The index counts only the positive-length pieces to its left. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Set

def splice (A C : ℝ → ℝ) (y t : ℝ) := if t < y then A t else C t

inductive Word (P : ℝ → ℝ) (δ η K : ℝ) : ℕ → ℕ → ℝ → ℝ → (ℝ → ℝ) → Prop where
  | single {x y Q} (i : ℕ) (hx : OnGrid δ x) (hy : OnGrid δ y) (hlt : x < y)
      (hq : Allowed P δ K Q) : Word P δ η K i 1 x y (tilt Q η (i+1))
  | join {i k l x y z A C}
      (left : Word P δ η K i k x y A) (right : Word P δ η K (i+k) l y z C) :
      Word P δ η K i (k+l) x z (splice A C y)

structure Ready (b P : ℝ → ℝ) (δ η K : ℝ) (i k : ℕ) (x y : ℝ) (A : ℝ → ℝ) : Prop where
  word : Word P δ η K i k x y A
  mono : MonotoneOn A (Icc x y)
  est : ∀ t ∈ Icc x y, ∃ j : ℕ, i < j ∧ j ≤ i+k ∧ |A t - b t - η*(t+4*j)| ≤ η

variable {b U P A C : ℝ → ℝ} {δ η K L ε x y z : ℝ} {i k l : ℕ}

theorem Ready.join (h : Ready b P δ η K i k x y A)
    (g : Ready b P δ η K (i+k) l y z C) (hb : Monotone b) (hn : 0 ≤ η) :
    Ready b P δ η K i (k+l) x z (splice A C y) := by
  refine ⟨.join h.word g.word,?_,?_⟩
  · intro s hs t ht hst
    unfold splice
    by_cases hs' : s < y
    · rw [ite_eq_left hs']
      split
      · rename_i ht'
        exact h.mono ⟨hs.1,hs'.le⟩ ⟨ht.1,ht'.le⟩ hst
      rename_i ht'
      obtain ⟨a,_,ha,ea⟩ := h.est s ⟨hs.1,hs'.le⟩
      obtain ⟨c,hc,_,ec⟩ := g.est t ⟨le_of_not_gt ht',ht.2⟩
      have he : (a:ℝ)+1 ≤ c := by exact_mod_cast (show a+1 ≤ c by omega)
      have eh := mul_le_mul_of_nonneg_left (show s+4*a+4 ≤ t+4*c by linarith) hn
      linarith [hb hst,(abs_le.mp ea).2,(abs_le.mp ec).1]
    have hs'' := le_of_not_gt hs'
    rw [ite_eq_right hs',ite_eq_right (not_lt.mpr (hs''.trans hst))]
    exact g.mono ⟨hs'',hs.2⟩ ⟨hs''.trans hst,ht.2⟩ hst
  intro t ht
  unfold splice
  split
  · rename_i hl
    obtain ⟨j,hj,hj',he⟩ := h.est t ⟨ht.1,hl.le⟩
    exact ⟨j,hj,by omega,he⟩
  rename_i hl
  obtain ⟨j,hj,hj',he⟩ := g.est t ⟨le_of_not_gt hl,ht.2⟩
  exact ⟨j,by omega,by omega,he⟩

theorem Control.build (h : Control b U P δ η K L ε) (p : Pieces b U x y k)
    (hx : -1 ≤ x) (hy : y ≤ 1) (ht : cut δ x < cut δ y) (i : ℕ) :
    ∃ l ≤ k, ∃ A, Ready b P δ η K i l (cut δ x) (cut δ y) A := by
  induction p generalizing i with
  | empty => exact False.elim (lt_irrefl _ ht)
  | @single x y hlt he =>
    obtain ⟨Q,hq,hm,hb⟩ := h.single hx hy hlt he (i+1)
    refine ⟨1,le_rfl,_,.single i (cut_grid _ _) (cut_grid _ _) ht hq,hm,fun t hu =>
      ⟨i+1,by omega,le_rfl,?_⟩⟩
    unfold tilt
    rw [add_sub_right_comm,add_sub_cancel_right]
    exact hb t hu
  | @join x y z m n left right ih jh =>
    have hy₁ := hx.trans (ordered left)
    have hy₂ := (ordered right).trans hy
    rcases (cut_mono h.pos (ordered left)).eq_or_lt with e|lt
    · rw [e] at ht ⊢
      obtain ⟨j,hj,A,hA⟩ := jh hy₁ hy ht i
      exact ⟨j,by omega,A,hA⟩
    obtain ⟨j,hj,A,hA⟩ := ih hx hy₂ lt i
    rcases (cut_mono h.pos (ordered right)).eq_or_lt with e|lt'
    · rw [←e]
      exact ⟨j,by omega,A,hA⟩
    obtain ⟨r,hr,C,hC⟩ := jh hy₁ hy lt' (i+j)
    exact ⟨j+r,by omega,_,hA.join hC h.mono (h.pos.le.trans h.small)⟩

theorem Ready.uniform (h : Ready b P δ η K 0 k (-1) 1 A) (hn : 0 ≤ η) (t : ℝ) (ht : |t| ≤ 1) :
    |A t - b t| ≤ (4*(k:ℝ)+2)*η := by
  obtain ⟨j,_,hj,he⟩ := h.est t (abs_le.mp ht)
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
  have h₁ := mul_le_mul_of_nonneg_left (show t+4*j ≤ 1+4*k by linarith [abs_le.mp ht]) hn
  have h₂ := mul_le_mul_of_nonneg_left (show -1 ≤ t+4*j by
    linarith [abs_le.mp ht,Nat.cast_nonneg (α := ℝ) j]) hn
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hn]

end Witsenhausen.Grid

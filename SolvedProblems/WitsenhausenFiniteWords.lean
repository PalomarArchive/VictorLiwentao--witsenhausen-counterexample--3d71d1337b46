module
public import SolvedProblems.WitsenhausenCoverage

/-! Finiteness of the set of functions described by the retained words.
We bound it by closing the finite family of tilted pieces under splicing
at grid points, for at most the allowed number of levels. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Set

def boundedGrid (δ K : ℝ) := {x : ℝ | OnGrid δ x ∧ |x| ≤ K}

theorem finite_grid {δ : ℝ} (hδ : 0 < δ) (K : ℝ) : (boundedGrid δ K).Finite := by
  apply ((finite_Icc (-⌈K/δ⌉) ⌈K/δ⌉).image (fun m : ℤ => δ*(m:ℝ))).subset
  rintro _ ⟨⟨m,rfl⟩,h⟩
  rw [abs_mul,abs_of_pos hδ] at h
  have he := abs_le.mp (((le_div_iff₀' hδ).mpr h).trans (Int.le_ceil _))
  refine ⟨m,⟨?_,?_⟩,rfl⟩
  · exact_mod_cast he.1
  exact_mod_cast he.2

def polynomials (B n : ℕ) : Set (ℝ → ℝ) :=
  {P | ∃ a, Coefficients B n a ∧ P = realPoly (D B n+1) a}

theorem finite_polynomials (B n : ℕ) : (polynomials B n).Finite := by
  let N := D B n + 1
  let S := boundedGrid (mesh B n) ((2:ℝ)^(64*rNat B n^2))
  have hS : S.Finite := finite_grid (pow_pos (tau_pos _ _) _) _
  have ht : {v : Fin N → ℝ | ∀ j, v j ∈ S}.Finite := Set.Finite.pi' (fun _ => hS)
  apply (ht.image (fun v x => ∑ j : Fin N, v j*x^(j:ℕ))).subset
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨fun j => a j,fun j => ha j,funext fun x =>
    Fin.sum_univ_eq_sum_range (fun j => a j*x^j) N⟩

def atoms (B n : ℕ) : Set (ℝ → ℝ) :=
  image2 (fun Q i => tilt Q (eta B n) i)
    (polynomials B n ∪ (fun c : ℝ => fun _ : ℝ => c) '' boundedGrid (mesh B n) (K B n))
    (Icc 1 (M B n))

def pool (B n : ℕ) : ℕ → Set (ℝ → ℝ)
  | 0 => atoms B n
  | k+1 => pool B n k ∪ image2 (fun p y => splice p.1 p.2 y)
      (pool B n k ×ˢ pool B n k) (boundedGrid (mesh B n) 1)

theorem finite_pool (B n k : ℕ) : (pool B n k).Finite := by
  have hp : 0 < mesh B n := pow_pos (tau_pos _ _) _
  induction k with
  | zero =>
    exact Set.Finite.image2 _ ((finite_polynomials B n).union
      ((finite_grid hp _).image _)) (finite_Icc _ _)
  | succ k ih =>
    exact ih.union (Set.Finite.image2 _ (ih.prod ih) (finite_grid hp _))

theorem pool_mono (B n : ℕ) : Monotone (pool B n) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

theorem shape {P A : ℝ → ℝ} {δ η K x y : ℝ} {i k : ℕ} (w : Word P δ η K i k x y A) :
    x < y ∧ OnGrid δ x ∧ OnGrid δ y ∧ 0 < k := by
  induction w with
  | single _ hx hy h _ => exact ⟨h,hx,hy,by decide⟩
  | join _ _ hl hr =>
    exact ⟨hl.1.trans hr.1,hl.2.1,hr.2.2.1,Nat.add_pos_left hl.2.2.2 _⟩

theorem word_mem {P A : ℝ → ℝ} {x y : ℝ} {i k B n : ℕ} (hp : P ∈ polynomials B n)
    (w : Word P (mesh B n) (eta B n) (K B n) i k x y A) (hx : -1 ≤ x) (hy : y ≤ 1)
    (hk : i+k ≤ M B n) : A ∈ pool B n k := by
  induction w with
  | @single x y Q i _ _ _ hq =>
    apply pool_mono B n (Nat.zero_le 1)
    refine ⟨Q,?_,i+1,⟨by omega,hk⟩,rfl⟩
    rcases hq with rfl|⟨c,hc,hc',rfl⟩
    · exact .inl hp
    exact .inr ⟨c,⟨hc,hc'⟩,rfl⟩
  | @join i j l x y z A C left right ih jh =>
    obtain ⟨h₁,_,hg,hj⟩ := shape left
    obtain ⟨h₂,_,_,hl⟩ := shape right
    have hA := ih hx (h₂.le.trans hy) (by omega)
    have hC := jh (hx.trans h₁.le) hy (by omega)
    have hym : y ∈ boundedGrid (mesh B n) 1 :=
      ⟨hg,abs_le.mpr ⟨hx.trans h₁.le,h₂.le.trans hy⟩⟩
    apply pool_mono B n (show max j l + 1 ≤ j+l by omega)
    rw [pool]
    exact .inr ⟨(A,C),⟨pool_mono B n (le_max_left _ _) hA,
      pool_mono B n (le_max_right _ _) hC⟩,y,hym,rfl⟩

theorem finite_admissible (B n : ℕ) : {A | Admissible B n A}.Finite := by
  apply ((finite_pool B n (M B n)).image (fun p t => p (t/radius B n))).subset
  rintro _ ⟨a,ha,k,hk,p,hw,rfl,_,_⟩
  exact ⟨p,pool_mono B n hk (word_mem (B := B) (n := n) ⟨a,ha,rfl⟩ hw le_rfl le_rfl
    (by omega)),rfl⟩

end Witsenhausen.Grid

module
public import SolvedProblems.WitsenhausenDescription

/-! The O_B(p²) description bound with an explicit constant. The data fit
in a binary string of that length, including padding and the common
polynomial. This is a storage bound, independent of the cost of scoring. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
variable {B n : ℕ}

def storage (B n : ℕ) :=
  bits B n * (D B n+1) + (3+M B n+bits B n)*(2*M B n)

theorem instruction_card (B n : ℕ) :
    Fintype.card (Instruction B n) ≤ 2^(3+M B n+bits B n) := by
  simp only [Instruction,FieldCode,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  have hm : M B n + 1 ≤ 2^M B n := Nat.lt_two_pow_self
  have hb : 0 < 2^bits B n := by positivity
  rw [pow_add,pow_add]
  nlinarith [Nat.mul_le_mul_right (2^bits B n) hm]

theorem description_card (B n : ℕ) : Fintype.card (Description B n) ≤ 2^storage B n := by
  rw [storage,pow_add,pow_mul,pow_mul]
  simp only [Description,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (instruction_card B n) _)

def scaleFactor (B : ℕ) := 260 + 256*(32*B^2)^2

theorem storage_level (B n : ℕ) :
    storage B n ≤ 9 * (scaleFactor B * height B n^2)^2 := by
  let q := scaleFactor B * height B n^2
  have hh : 1 ≤ height B n^2 := by
    have : 11 ≤ height B n := by unfold height; omega
    nlinarith
  have hq : q = 260*height B n^2 + 256*rNat B n^2 := by
    unfold q scaleFactor rNat
    ring
  have h₁ : bits B n ≤ q := by unfold bits shiftBits; omega
  have h₂ : D B n + 1 ≤ q := by unfold D; omega
  have h₃ : 3 + M B n + bits B n ≤ 4*q := by unfold M; omega
  have h₄ : 2*M B n ≤ 2*q := by unfold M; omega
  exact (Nat.add_le_add (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ h₄)).trans
    (show q*q+4*q*(2*q) ≤ 9*q^2 by exact le_of_eq (by ring))

def bitConstant (B : ℕ) := 9*(scaleFactor B * (4*(B+11)^2))^2

theorem storage_precision {p : ℕ} (hp : n^2 < p) :
    storage B n ≤ bitConstant B * p^2 := by
  have h₁ : (n+1)^2 ≤ 4*p := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  have h₂ : height B n ≤ (n+1)*(B+11) := by
    unfold height
    nlinarith
  have h₃ : height B n ^ 2 ≤ 4*p*(B+11)^2 := by
    apply (Nat.pow_le_pow_left h₂ 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ h₁
  apply (storage_level B n).trans
  calc
    _ ≤ 9 * (scaleFactor B * (4*p*(B+11)^2))^2 := by gcongr
    _ = _ := by unfold bitConstant; ring

/-- Lean level n denotes paper level n+1. In particular the bound applies
when n² < p ≤ (n+1)², the level prescribed for positive precision p. -/
theorem description_bits (B : ℕ) :
    ∃ C : ℕ, ∀ p n : ℕ, n^2 < p → p ≤ (n+1)^2 →
      ∃ read : (Fin (C*p^2) → Bool) → ℝ → ℝ, ∀ A, Admissible B n A → ∃ v, read v = A := by
  refine ⟨bitConstant B,fun p n hp _ => ?_⟩
  have hcard : Fintype.card (Description B n) ≤ Fintype.card (Fin (bitConstant B*p^2) → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (description_card B n).trans (Nat.pow_le_pow_right (by decide) (storage_precision hp))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let read := Function.extend e (decode B n) (fun _ _ => 0)
  refine ⟨read,fun A hA => ?_⟩
  obtain ⟨d,rfl⟩ := encode_admissible hA
  exact ⟨e d,e.injective.extend_apply _ _ _⟩

end Witsenhausen.Grid

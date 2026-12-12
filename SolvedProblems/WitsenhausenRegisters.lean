module
public import SolvedProblems.WitsenhausenCatalogue

/-! A fixed-width signed integer field for grid coefficients, constant
values and internal cuts at level n+1. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
variable {B n : ℕ}

def shiftBits (B n : ℕ) := 64*rNat B n^2 + height B n^2*256
def bits (B n : ℕ) := shiftBits B n + 2
abbrev FieldCode (B n : ℕ) := Fin (2^bits B n)

def unpack (B n : ℕ) (v : FieldCode B n) : ℝ :=
  mesh B n*((v.val:ℝ) - 2^shiftBits B n)

def cap (B n : ℕ) := (2:ℝ)^(64*rNat B n^2)

theorem cap_one (B n : ℕ) : 1 ≤ cap B n := one_le_pow₀ (by norm_num)

theorem cap_K (B n : ℕ) : K B n ≤ cap B n := by
  by_cases h : B = 0
  · simp [h,K,cap]
  have hh : 11 ≤ height B n := by unfold height; omega
  have hr : B ≤ rNat B n := by
    unfold rNat
    have hp : 1 ≤ B := by omega
    nlinarith [Nat.mul_le_mul_left (32*B^2) hh]
  have hx : 1 ≤ rNat B n := by omega
  have he : 16*(32*B^4)*rNat B n ≤ 2^(64*rNat B n^2) := by
    calc
      _ ≤ 16*(32*(2^rNat B n)^4)*(2^rNat B n) := by
        have h1 : rNat B n ≤ 2^rNat B n := Nat.lt_two_pow_self.le
        gcongr
        exact hr.trans h1
      _ = 2^(4+(5+rNat B n*4)+rNat B n) := by
        rw [pow_add,pow_add,pow_add,pow_mul]
        norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  rw [K,←rNat_eq,cap]
  exact_mod_cast he

theorem packed {x : ℝ} (hg : OnGrid (mesh B n) x) (hx : |x| ≤ cap B n) :
    ∃ v : FieldCode B n, unpack B n v = x := by
  obtain ⟨m,rfl⟩ := hg
  have hp : 0 < mesh B n := pow_pos (tau_pos _ _) _
  have he : cap B n = mesh B n * 2^shiftBits B n := by
    rw [cap,mesh,tau_eq,← pow_mul,div_pow,one_pow,shiftBits,pow_add]
    field_simp
  rw [he,abs_mul,abs_of_pos hp] at hx
  have hm : |m| ≤ (2:ℤ)^shiftBits B n := by exact_mod_cast (le_of_mul_le_mul_left hx hp)
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  let j := m + 2^shiftBits B n
  have hj : 0 ≤ j := by unfold j; linarith
  have hval : (j.toNat:ℤ) = j := Int.toNat_of_nonneg hj
  have hj' : j.toNat < 2^bits B n := by
    have ht : (j.toNat:ℤ) < (2:ℤ)^bits B n := by
      rw [hval,bits,pow_add]
      unfold j
      linarith [show 0 < (2:ℤ)^shiftBits B n by positivity]
    exact_mod_cast ht
  refine ⟨⟨j.toNat,hj'⟩,?_⟩
  change mesh B n * ((j.toNat:ℝ)-2^shiftBits B n) = _
  have hval' : (j.toNat:ℝ) = (m:ℝ)+2^shiftBits B n := by exact_mod_cast hval
  rw [hval',add_sub_cancel_right]

end Witsenhausen.Grid

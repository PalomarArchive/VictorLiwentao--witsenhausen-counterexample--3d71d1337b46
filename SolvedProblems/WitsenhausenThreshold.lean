module
public import SolvedProblems.WitsenhausenLimit

/-! Inverse thresholds in §§3 and 5. Using the volume of a strict sublevel
set avoids making a convention at a jump of the finite encoder. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory ProbabilityTheory Set Filter Topology

def cut (R : ℝ) (a : ℝ → ℝ) (s : ℝ) := {t | a t < s} ∩ Icc (-R) R
def encode (R : ℝ) (a : ℝ → ℝ) (s : ℝ) := -R + volume.real (cut R a s)
def inverse (b : ℝ → ℝ) (s : ℝ) := sSup {t | b t ≤ s}

theorem encode_eq (R s : ℝ) {a : ℝ → ℝ} (ha : Measurable a) :
    encode R a s = -R + ∫ t in Icc (-R) R, {t | a t < s}.indicator (1 : ℝ → ℝ) t := by
  have h := measurableSet_lt ha (measurable_const (a := s))
  rw [integral_indicator_one h, Measure.real,Measure.restrict_apply h]
  rfl

variable {R B C s t : ℝ} {a b : ℝ → ℝ}
theorem cut_fin (R : ℝ) (a : ℝ → ℝ) (s : ℝ) : volume (cut R a s) ≠ ⊤ :=
  ne_of_lt ((measure_mono (show cut R a s ⊆ Icc (-R) R from inter_subset_right)).trans_lt
    (by rw [Real.volume_Icc]; finiteness))

theorem encode_mono (R : ℝ) (a : ℝ → ℝ) : Monotone (encode R a) :=
  fun _ u h => add_le_add le_rfl (measureReal_mono
    (fun _ hx => ⟨lt_of_lt_of_le hx.1 h,hx.2⟩) (cut_fin R a u))

theorem encode_mem (h : 0 ≤ R) (a : ℝ → ℝ) (s : ℝ) : encode R a s ∈ Icc (-R) R := by
  have hm := measureReal_mono (μ := volume) (show cut R a s ⊆ Icc (-R) R from inter_subset_right) (by rw [Real.volume_Icc]; finiteness)
  rw [Real.volume_real_Icc,max_eq_left (by linarith)] at hm
  exact ⟨le_add_of_nonneg_right measureReal_nonneg, by unfold encode; linarith⟩

theorem le_encode (ha : MonotoneOn a (Icc (-R) R)) (ht : t ∈ Icc (-R) R)
    (hs : a t < s) : t ≤ encode R a s := by
  have hm := measureReal_mono (show Icc (-R) t ⊆ cut R a s from fun x hx => by
    have h : x ∈ Icc (-R) R := ⟨hx.1,hx.2.trans ht.2⟩
    exact ⟨lt_of_le_of_lt (ha h ht hx.2) hs,h⟩) (cut_fin R a s)
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ht.1)] at hm
  unfold encode
  linarith

theorem encode_le (ha : MonotoneOn a (Icc (-R) R)) (ht : t ∈ Icc (-R) R)
    (hs : s ≤ a t) : encode R a s ≤ t := by
  have hm := measureReal_mono (μ := volume) (show cut R a s ⊆ Icc (-R) t from fun x hx =>
    ⟨hx.2.1, le_of_not_gt fun h => (not_lt.mpr (hs.trans (ha ht hx.2 h.le))) hx.1⟩) (by rw [Real.volume_Icc]; finiteness)
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ht.1)] at hm
  unfold encode
  linarith

def envelope (B C s : ℝ) := 2*B*(|s|+1) + Real.sqrt (2*B*C)
def growth (B C t y : ℝ) : Prop := t^2/(2*B)-C-|t| ≤ t*y

theorem envelope_pos (hB : 0 < B) (C s : ℝ) : 0 < envelope B C s := by
  unfold envelope
  positivity

theorem beyond (hB : 0 < B) (h : growth B C t (a t))
    (ht : envelope B C s < |t|) : t*s < t*a t := by
  have hp := Real.sqrt_nonneg (2*B*C)
  unfold envelope at ht
  have hp' : Real.sqrt (2*B*C) < |t| := by
    linarith [show 0 < 2*B*(|s|+1) by positivity]
  have hu : 2*B*C < |t| * (|t|-2*B*(|s|+1)) := by
    apply lt_of_le_of_lt (show 2*B*C ≤ (Real.sqrt (2*B*C))^2 by rw [Real.sq_sqrt']; exact le_max_left _ _)
    rw [sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp'.le hp) (mul_lt_mul_of_pos_left (by linarith) (hp.trans_lt hp'))
  apply lt_of_lt_of_le _ h
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  nlinarith [sq_abs t, mul_le_mul_of_nonneg_right
    (show t*s ≤ |t| * |s| by rw [← abs_mul]; exact le_abs_self _) hB.le]

theorem encode_bound (hB : 0 < B) (hR : 0 ≤ R) (ha : MonotoneOn a (Icc (-R) R))
    (hg : ∀ t ∈ Icc (-R) R, growth B C t (a t)) (s : ℝ) :
    |encode R a s| ≤ envelope B C s := by
  have hm := encode_mem hR a s
  have hp := envelope_pos hB C s
  apply abs_le.mpr
  constructor
  · by_contra! h
    obtain ⟨t,h₁,h₂⟩ := exists_between h
    have ht : t ∈ Icc (-R) R := ⟨hm.1.trans h₁.le,by linarith⟩
    have he := beyond hB (hg t ht) (by linarith [neg_le_abs t] : envelope B C s < |t|)
    exact h₁.not_ge (le_encode ha ht (by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg (show t ≤ 0 by linarith) (sub_nonneg.mpr hh)]))
  · by_contra! h
    obtain ⟨t,h₁,h₂⟩ := exists_between h
    have ht : t ∈ Icc (-R) R := ⟨by linarith,h₂.le.trans hm.2⟩
    have he := beyond hB (hg t ht) (h₁.trans_le (le_abs_self t))
    exact h₂.not_ge (encode_le ha ht (lt_of_mul_lt_mul_left he (by linarith)).le)

end Witsenhausen

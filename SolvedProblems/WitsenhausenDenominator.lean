module
public import SolvedProblems.WitsenhausenQuotient
public import SolvedProblems.WitsenhausenTails

/-! Denominator control in Lemma 4.1. Comparing two Gaussian kernels
directly avoids differentiation of the logarithm under the integral. -/
@[expose] public section
noncomputable section
namespace Witsenhausen
open MeasureTheory

variable {R Z z x : ℝ}

theorem mass_floor (hR : 0 ≤ R) (a : ℝ → ℝ) (hz : |z| ≤ Z) :
    Real.exp (-((Z+R)^2/2)) ≤ mass (encode R a) z := by
  have hi := int_kernel (encode_mono R a).measurable z
  have h (s : ℝ) : Real.exp (-((Z+R)^2/2)) ≤ kernel z (encode R a s) := by
    have he := (abs_sub z (encode R a s)).trans
      (add_le_add hz (abs_le.mpr (encode_mem hR a s)))
    rw [kernel,Real.exp_le_exp]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) he 2,sq_abs (z-encode R a s)]
  simpa [mass,integral_const] using integral_mono (integrable_const _) hi h

theorem kernel_close {T y : ℝ} (ht : 0 < T) (hz : |z-y| ≤ T) (hx : |x-y| ≤ T)
    (h : |z-x| ≤ 1/(10*T)) : kernel z y ≤ (10/9)*kernel x y := by
  have hd : |(x-y)^2 - (z-y)^2| ≤ 1/5 := by
    rw [sq_sub_sq,abs_mul,sub_sub_sub_cancel_right,abs_sub_comm,mul_comm]
    apply le_trans (mul_le_mul h ((abs_add_le _ _).trans (add_le_add hx hz))
      (abs_nonneg _) (by positivity))
    exact le_of_eq (by field_simp; ring)
  have hu : Real.exp (1/10) ≤ 10/9 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (kernel_pos x y).le)
  rw [kernel,kernel,← Real.exp_add,Real.exp_le_exp]
  linarith [le_abs_self ((x-y)^2 - (z-y)^2)]

theorem mass_close (hR : 0 ≤ R) (ht : 0 < Z+R) (a : ℝ → ℝ) (hz : |z| ≤ Z)
    (hx : |x| ≤ Z) (h : |z-x| ≤ 1/(10*(Z+R))) :
    mass (encode R a) z ≤ (10/9)*mass (encode R a) x := by
  have hi := int_kernel (encode_mono R a).measurable
  rw [mass,mass,←integral_const_mul]
  apply integral_mono (hi z) ((hi x).const_mul _)
  intro s
  have he : |encode R a s| ≤ R := abs_le.mpr (encode_mem hR a s)
  exact kernel_close ht ((abs_sub _ _).trans (add_le_add hz he))
    ((abs_sub _ _).trans (add_le_add hx he)) h

theorem ratio_bound {p q P Q ε : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h₁ : p ≤ (10/9)*q) (h₂ : q ≤ (10/9)*p) (he : ε ≤ 1/32)
    (hP : |P-p| ≤ p*ε) (hQ : |Q-q| ≤ q*ε) :
    0 < Q ∧ |1 - P/Q| ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hP.trans (mul_le_mul_of_nonneg_left he hp.le))
  obtain ⟨hl',hu'⟩ := abs_le.mp (hQ.trans (mul_le_mul_of_nonneg_left he hq.le))
  have h : 0 < Q := by linarith
  refine ⟨h,?_⟩
  rw [abs_le,le_sub_comm,sub_le_comm,div_le_iff₀ h,le_div_iff₀ h]
  constructor <;> linarith

/-- Absolute errors against the minimum kernel suffice for both the
relative-error and geometric truncation estimates on one scoring cell. -/
theorem scoring_cell (hR : 0 ≤ R) (ht : 0 < Z+R) (a : ℝ → ℝ) (hz : |z| ≤ Z)
    (hx : |x| ≤ Z) (h : |z-x| ≤ 1/(10*(Z+R))) {P M d ε : ℝ}
    (he : 0 ≤ ε) (hu : ε ≤ 1/32)
    (hP : |P-mass (encode R a) z| ≤ Real.exp (-((Z+R)^2/2))*ε)
    (hM : |M-first (encode R a) z| ≤ Real.exp (-((Z+R)^2/2))*ε)
    (hd : |d-mass (encode R a) x| ≤ Real.exp (-((Z+R)^2/2))*ε) (N : ℕ) :
    0 < P ∧ 0 < d ∧ |1-P/d| ≤ 1/4 ∧
    |geometric P M d N - (first (encode R a) z)^2 / mass (encode R a) z| ≤
      (1/4:ℝ)^(N+1) * (M^2/P) + 8*(R+1)^2*mass (encode R a) z*ε := by
  have hz' := mul_le_mul_of_nonneg_right (mass_floor hR a hz) he
  have hx' := mul_le_mul_of_nonneg_right (mass_floor hR a hx) he
  have hp := mass_pos (encode_mono R a).measurable
  obtain ⟨hd',hr⟩ := ratio_bound (hp z) (hp x) (mass_close hR ht a hz hx h)
    (mass_close hR ht a hx hz (by rwa [abs_sub_comm])) hu (hP.trans hz') (hd.trans hx')
  obtain ⟨hP',_,hq⟩ := quotient_error hR (hp z) (first_bound hR a z) he
    (by linarith) (hP.trans hz') (hM.trans hz')
  exact ⟨hP',hd',hr,(abs_sub_le _ (M^2/P) _).trans
    (add_le_add (geometric_error hP' hd' hr N) hq)⟩

theorem kernel_floor_dyadic (T : ℕ) :
    (1/2:ℝ)^(T^2) ≤ Real.exp (-((T:ℝ)^2/2)) := by
  have hh : (1:ℝ)/2 ≤ Real.exp (-(1/2)) := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    norm_num
  apply (pow_le_pow_left₀ (by norm_num) hh (T^2)).trans
  rw [←Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

theorem truncation_scale (B n : ℕ) :
    (1/4:ℝ)^(32*height B n^2+1) ≤ tau B n^60/4 := by
  rw [pow_succ,show (1:ℝ)/4 = (1/2)^2 by norm_num,←pow_mul,
    show 2*(32*height B n^2) = height B n^2*64 by ring,pow_mul,←tau_eq]
  linarith [tau_pow B n (show 60 ≤ 64 by decide)]

/-- Pointwise error at the actual dyadic precision and geometric degree
of the scoring algorithm. T is the integer bound Z₀ + R. -/
theorem scoring_cell_bound (hR : 0 ≤ R) (ht : 0 < Z+R) (a : ℝ → ℝ) (hz : |z| ≤ Z)
    (hx : |x| ≤ Z) (h : |z-x| ≤ 1/(10*(Z+R))) {T : ℕ} (hT : Z+R = T)
    (B n : ℕ) {P M d : ℝ}
    (hP : |P-mass (encode R a) z| ≤ (1/2:ℝ)^(T^2)*tau B n^60)
    (hM : |M-first (encode R a) z| ≤ (1/2:ℝ)^(T^2)*tau B n^60)
    (hd : |d-mass (encode R a) x| ≤ (1/2:ℝ)^(T^2)*tau B n^60) :
    0 < P ∧ 0 < d ∧ |1-P/d| ≤ 1/4 ∧
    |geometric P M d (32*height B n^2) - (first (encode R a) z)^2 / mass (encode R a) z| ≤
      9*(R+1)^2*mass (encode R a) z*tau B n^60 := by
  have hp := mass_pos (encode_mono R a).measurable z
  have he := tau_pos B n
  have hn : 0 ≤ tau B n^60 := by positivity
  have hu : tau B n^60 ≤ 1/32 := by
    apply (tau_pow B n (show 5 ≤ 60 by decide)).trans
    apply (pow_le_pow_left₀ he.le (tau_le B n) 5).trans
    norm_num
  have hf : (1/2:ℝ)^(T^2) ≤ Real.exp (-((Z+R)^2/2)) := by
    rw [hT]
    exact kernel_floor_dyadic T
  have ha := mul_le_mul_of_nonneg_right hf hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scoring_cell hR ht a hz hx h hn hu
    (hP.trans ha) (hM.trans ha) (hd.trans ha) (32*height B n^2)
  refine ⟨h₁,h₂,h₃,h₄.trans ?_⟩
  let p := mass (encode R a) z
  have hsmall : (1/2:ℝ)^(T^2)*tau B n^60 ≤ p*(1/32) :=
    mul_le_mul (hf.trans (mass_floor hR a hz)) hu hn hp.le
  have hl : p/2 ≤ P := by linarith [(abs_le.mp (hP.trans hsmall)).1]
  have hm : |M| ≤ (R+1)*p := by
    linarith [abs_sub_abs_le_abs_sub M (first (encode R a) z),
      first_bound hR a z,hM.trans hsmall]
  have hb : M^2/P ≤ 2*(R+1)^2*p := by
    rw [div_le_iff₀ h₁]
    have hu' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(R+1)^2*p by
      unfold p; positivity)
    linarith [pow_le_pow_left₀ (abs_nonneg _) hm 2,sq_abs M]
  have hlast := mul_le_mul (truncation_scale B n) hb (by positivity) (by positivity)
  change _ + 8*(R+1)^2*p*tau B n^60 ≤ 9*(R+1)^2*p*tau B n^60
  linarith [show 0 ≤ (R+1)^2*p*tau B n^60 by unfold p; positivity]

end Witsenhausen

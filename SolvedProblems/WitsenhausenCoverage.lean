module
public import SolvedProblems.WitsenhausenRetention
public import SolvedProblems.WitsenhausenTransfer

/-! Every optimal Borel pair admits a retained word at every level, with
the three errors of Proposition 3.1. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
open Set

open MeasureTheory
variable {lam σ : ℝ} {B : ℕ} {f g b : ℝ → ℝ}

theorem scaled_mem {R t : ℝ} (hr : 0 < R) (ht : t ∈ Icc (-R) R) :
    t/R ∈ Icc (-1:ℝ) 1 := by
  rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr,neg_one_mul,one_mul]
  exact ht

theorem optimal_word (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) :
    ∃ A, Admissible B n A ∧ ∀ t ∈ window B n, dist (A t) (b t) ≤ tau B n^60 := by
  let R := radius B n
  let U := contact lam σ f R
  let β := fun t => b (R*t)
  have h₀ := (radius_bounds h n).1
  have hr : 0 < R := by unfold R; linarith [(radius_large h h₀).1]
  have ht := tau_pos B n
  have hδ : 0 < mesh B n := pow_pos ht _
  have hb : Monotone b := by
    obtain ⟨r,hr',eq⟩ := optimal_tilt_threshold h.lam_pos h.sigma hf hg opt hu
    rw [←eq]
    exact (threshold_spec hr'.strict.monotone hr'.unbounded).1
  obtain ⟨⟨m,hm,hp⟩,hb',_⟩ := counting_skipped_intervals h hf hg opt hu h₀
  have hm' : m ≤ M B n := by
    rw [←rNat_eq] at hm
    unfold M
    exact_mod_cast hm
  have p : Pieces β U (-1) 1 m := by
    have hs := rescale hp hr
    change Pieces β U (-R/R) (R/R) m at hs
    rwa [neg_div,div_self hr.ne'] at hs
  obtain ⟨hd,hL,hL'⟩ := contact_regular h hf opt h₀
  obtain ⟨a,ha,e,e',he,he',he₁,he₂⟩ := contact_approximation h hf opt n
  let P := realPoly (D B n) a
  have ctrl : Control β U P (mesh B n) (eta B n) (K B n) (R^12) (tau B n^120) := by
    refine ⟨hδ,tau_pow B n (by decide : 64 ≤ 256),(endpoints B n).1,
      fun _ _ hxy => hb (mul_le_mul_of_nonneg_left hxy hr.le),?_,
      lip_pieces p (by positivity) hL le_rfl le_rfl,hL,hL',hd,?_,?_,by positivity,tilt_budget B n⟩
    · intro t ht'
      have hrt : |R*t| ≤ R := by
        rw [abs_mul,abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le (abs_le.mpr ht')
      exact (add_le_add (hb' _ hrt)
        (show mesh B n ≤ 1 from pow_le_one₀ ht.le (by linarith [tau_le B n]))).trans (size_room h n)
    · unfold P realPoly
      fun_prop
    intro t ht'
    obtain ⟨h₁,h₂⟩ := he₂ t (abs_le.mpr ht')
    exact ⟨h₁.trans (by linarith),h₂.trans (by linarith)⟩
  have hs : cut (mesh B n) (-1) < cut (mesh B n) 1 := by
    rw [(endpoints B n).1,(endpoints B n).2]; norm_num
  obtain ⟨k,hk,C,hC⟩ := ctrl.build p le_rfl le_rfl hs 0
  rw [(endpoints B n).1,(endpoints B n).2] at hC
  let A := fun t => C (t/R)
  have hmA : MonotoneOn A (window B n) :=
    fun _ hx _ hy hxy => hC.mono (scaled_mem hr hx) (scaled_mem hr hy)
      (div_le_div_of_nonneg_right hxy hr.le)
  have heA (t) (ht' : t ∈ window B n) : dist (A t) (b t) ≤ tau B n^60 := by
    have hh := (hC.uniform (pow_nonneg ht.le _) _ (abs_le.mpr (scaled_mem hr ht'))).trans
      (word_budget (hk.trans hm'))
    simpa only [β,mul_div_cancel₀ _ hr.ne',Real.dist_eq,A] using hh
  let a' := fun j => if j = D B n then 0 else a j
  have ha' : Coefficients B n a' := by
    intro j
    unfold a'
    split
    · exact ⟨⟨0,by simp⟩,by rw [abs_zero]; positivity⟩
    exact ha j
  have hpad : realPoly (D B n+1) a' = P := by
    funext t
    rw [realPoly,Finset.sum_range_succ]
    have hz : a' (D B n) = 0 := by simp [a']
    rw [hz,zero_mul,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show a' j = a j from ite_eq_right (Finset.mem_range.mp hj).ne]
  refine ⟨A,⟨a',ha',k,hk.trans hm',C,?_,rfl,hmA,retained h hf hg opt hu n heA⟩,heA⟩
  rw [hpad]
  exact hC.word

/-- Proposition 3.1. The same admissible word gives the uniform estimate,
the mean-square estimate and the excess reduced cost estimate. -/
theorem uniform_approximation (h : ParameterBox lam σ B) (hf : Measurable f) (hg : Measurable g)
    (opt : cost lam σ f g = value lam σ) (hu : ∀ t, normal {s | f s ≤ t} = normal (Iic (b t)))
    (n : ℕ) :
    ∃ A, Admissible B n A ∧
      (∀ t ∈ window B n, dist (A t) (b t) ≤ tau B n^60) ∧
      (∫ s, (encode (radius B n) A s - f s)^2 ∂normal) ≤ (tau B n^28)^2 ∧
      0 ≤ risk lam σ B n A - (value lam σ).toReal ∧
      risk lam σ B n A - (value lam σ).toReal ≤ tau B n^26 := by
  obtain ⟨A,ha,he⟩ := optimal_word h hf hg opt hu n
  have hm : MonotoneOn A (window B n) := by
    obtain ⟨_,_,_,_,_,_,_,hm,_⟩ := ha
    exact hm
  exact ⟨A,ha,he,threshold_transfer h hf hg opt hu n hm he⟩

end Witsenhausen.Grid

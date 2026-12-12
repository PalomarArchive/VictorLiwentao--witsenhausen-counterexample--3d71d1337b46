module
public import SolvedProblems.WitsenhausenRegisters

/-! A fixed-length encoding of each word. The shared polynomial is stored
once. Postfix instructions either form one tilted piece or join two pieces
at a rational cut. The remaining instructions are padding. -/
@[expose] public section
noncomputable section
namespace Witsenhausen.Grid
variable {B n : ℕ}

abbrev Instruction (B n : ℕ) := Option (Bool × Bool × Fin (M B n + 1) × FieldCode B n)
abbrev Description (B n : ℕ) :=
  (Fin (D B n+1) → FieldCode B n) × (Fin (2*M B n) → Instruction B n)

def execute (P : ℝ → ℝ) (s : List (ℝ → ℝ)) : Instruction B n → List (ℝ → ℝ)
  | none => s
  | some (false,tag,i,v) =>
    let Q := if tag then P else fun _ => unpack B n v
    tilt Q (eta B n) i :: s
  | some (true,_,_,v) =>
    match s with
    | C::A::rest => splice A C (unpack B n v) :: rest
    | _ => []

def decodedPoly (B n : ℕ) (u : Fin (D B n+1) → FieldCode B n) (x : ℝ) :=
  ∑ j, unpack B n (u j)*x^(j:ℕ)

def decode (B n : ℕ) (d : Description B n) (t : ℝ) : ℝ :=
  let P := decodedPoly B n d.1
  let s := (List.ofFn d.2).foldl (execute (B := B) (n := n) P) []
  (s.headD (fun _ => 0)) (t/radius B n)

theorem encode_poly {a : ℕ → ℝ} (ha : Coefficients B n a) :
    ∃ u, decodedPoly B n u = realPoly (D B n+1) a := by
  choose v hv using fun j => packed (ha j).1 (ha j).2
  refine ⟨fun j => v j,?_⟩
  funext t
  rw [decodedPoly,realPoly,Finset.sum_range]
  simp only [hv]

theorem encode_pieces {P A : ℝ → ℝ} {x y : ℝ} {i k : ℕ}
    (hw : Word P (mesh B n) (eta B n) (K B n) i k x y A)
    (hx : -1 ≤ x) (hy : y ≤ 1) (hk : i+k ≤ M B n) :
    ∃ l : List (Instruction B n), l.length + 1 = 2*k ∧
      ∀ s, l.foldl (execute (B := B) (n := n) P) s = A::s := by
  induction hw with
  | @single x y Q i _ _ _ hq =>
    let j : Fin (M B n+1) := ⟨i+1,by omega⟩
    rcases hq with rfl|⟨c,hc,hc',rfl⟩
    · exact ⟨[some (false,true,j,0)],rfl,fun _ => rfl⟩
    obtain ⟨v,hv⟩ := packed hc (hc'.trans (cap_K B n))
    subst c
    exact ⟨[some (false,false,j,v)],rfl,fun _ => rfl⟩
  | @join i j l x y z A C left right ih jh =>
    obtain ⟨h₁,_,hg,_⟩ := shape left
    have h₂ := (shape right).1
    obtain ⟨a,ha,he⟩ := ih hx (h₂.le.trans hy) (by omega)
    obtain ⟨b,hb,hf⟩ := jh (hx.trans h₁.le) hy (by omega)
    obtain ⟨v,hv⟩ := packed hg ((abs_le.mpr ⟨hx.trans h₁.le,h₂.le.trans hy⟩).trans (cap_one B n))
    refine ⟨a++b++[some (true,false,0,v)],?_,fun s => ?_⟩
    · simp only [List.length_append,List.length_singleton]
      omega
    rw [List.foldl_append,List.foldl_append,he,hf,←hv]
    rfl

theorem padding (k : ℕ) (P : ℝ → ℝ) (s : List (ℝ → ℝ)) :
    (List.replicate k (none : Instruction B n)).foldl (execute (B := B) (n := n) P) s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.foldl_cons,execute,ih]

theorem encode_admissible {A : ℝ → ℝ} (ha : Admissible B n A) :
    ∃ d : Description B n, decode B n d = A := by
  obtain ⟨a,ha,k,hk,p,hw,rfl,_,_⟩ := ha
  obtain ⟨u,hu⟩ := encode_poly ha
  obtain ⟨l,hl,he⟩ := encode_pieces hw le_rfl le_rfl (by omega)
  let t := l ++ List.replicate (2*M B n-l.length) none
  have ht : t.length = 2*M B n := by
    simp only [t,List.length_append,List.length_replicate]
    omega
  have hv : ∃ v : Fin (2*M B n) → Instruction B n, List.ofFn v = t := by
    rw [←ht]
    exact ⟨t.get,List.ofFn_get t⟩
  obtain ⟨v,hv⟩ := hv
  refine ⟨(u,v),?_⟩
  funext x
  simp only [decode,hu,hv,t,List.foldl_append,he,padding,List.headD_cons]

end Witsenhausen.Grid

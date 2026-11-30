import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18950
namespace PlaneOrdered
open PEqualNP.CircuitLowerBounds

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem eval_eq (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (wf gs x).getD o false := rfl

theorem wf_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    wf (gs ++ [g]) w = wf gs w ++ [g.op.eval (g.inputs.map fun i => (wf gs w).getD i false)] := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) : ∀ w : List Bool, (wf gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wf]
  | cons g gs ih =>
    intro w
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]; simp; omega

theorem wf_keep (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wf gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) i (by simp; omega)
    simp only [wf, List.foldl_cons] at this ⊢
    rw [this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wf_prefix (pre post : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length + pre.length) :
    (wf (pre ++ post) w).getD i false = (wf pre w).getD i false := by
  have : wf (pre ++ post) w = wf post (wf pre w) := by simp [wf, List.foldl_append]
  rw [this]
  exact wf_keep post _ i (by rw [wf_len]; exact hi)

theorem getD_snoc_lt (L : List Bool) (a : Bool) (w : ℕ) (h : w < L.length) :
    (L ++ [a]).getD w false = L.getD w false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (L : List Bool) (a : Bool) : (L ++ [a]).getD L.length false = a := by
  simp [List.getD_eq_getElem?_getD]

end PlaneOrdered
end PEqualNP.Outside.L_meta_18950
namespace Bank18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_18950.PlaneOrdered
abbrev Row (n : ℕ) := Fin n → Bool
abbrev Term (n : ℕ) := Set (Row n)
def base (n : ℕ) : Set (Term n) := {∅,Set.univ} ∪ Set.range (fun i : Fin n => {x : Row n | x i=true})
noncomputable def avail {n} (L : List (Term n)) : Set (Term n) := by
  classical
  exact base n ∪ ↑L.toFinset
def legal {n} (L : List (Term n)) := ∀ i T, L[i]? = some T →
    ∃ A ∈ avail (L.take i), ∃ B ∈ avail (L.take i), T=A∩B ∨ T=A∪B
def rd {n} (gs : List Gate) (i : ℕ) (x : Row n) := (wf gs (List.ofFn x)).getD i false
def wire {n} (gs : List Gate) (A : Term n) := ∃ i, i<n+gs.length ∧ ∀ x, x∈A ↔ rd gs i x=true
def repr {n} (gs : List Gate) (A : Term n) := A=∅ ∨ A=Set.univ ∨ wire gs A
def good (gs : List Gate) := Monotone2 (⟨gs,0⟩ : Circuit)
theorem raw {n} {A : Term n} (h : A∈base n) : repr [] A := by
  rcases h with h|⟨i,rfl⟩
  · rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨i.val,by simpa using i.isLt,?_⟩)
    intro x
    change x i=true ↔ (List.ofFn x).getD i.val false=true
    simp [List.getD_eq_getElem?_getD]
theorem extend {n} {gs : List Gate} {A : Term n} (h : repr gs A) (g : Gate) : repr (gs++[g]) A := by
  rcases h with h|h|⟨i,hi,ok⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨i,by simp; omega,?_⟩)
    intro x
    apply (ok x).trans
    rw [rd,rd,wf_prefix gs [g] _ _ (by simpa using hi)]
theorem synth {n} {gs : List Gate} {A B T : Term n} (m : good gs)
    (a : repr gs A) (b : repr gs B) (op : T=A∩B ∨ T=A∪B) :
    ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
      (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T := by
  have keep (h : repr gs T) : ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
      (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T :=
    ⟨gs,m,by omega,fun _ v => v,h⟩
  rcases a with rfl|rfl|⟨i,hi,ai⟩
  · rcases op with rfl|rfl
    · exact keep (by simp [repr])
    · exact keep (by simpa using b)
  · rcases op with rfl|rfl
    · exact keep (by simpa using b)
    · exact keep (by simp [repr])
  rcases b with rfl|rfl|⟨j,hj,bj⟩
  · rcases op with rfl|rfl
    · exact keep (by simp [repr])
    · exact keep (by simpa [repr] using (show repr gs A from Or.inr (Or.inr ⟨i,hi,ai⟩)))
  · rcases op with rfl|rfl
    · exact keep (by simpa [repr] using (show repr gs A from Or.inr (Or.inr ⟨i,hi,ai⟩)))
    · exact keep (by simp [repr])
  have add (op : GateOp) (ao : op=.and ∨ op=.or)
      (ev : ∀ x, x∈T ↔ op.eval [rd gs i x,rd gs j x]=true) :
      ∃ gs', good gs' ∧ gs'.length≤gs.length+1 ∧
        (∀ S : Term n, repr gs S → repr gs' S) ∧ repr gs' T := by
    let g : Gate := ⟨op,[i,j]⟩
    refine ⟨gs++[g],?_,by simp,fun _ h => extend h g,Or.inr (Or.inr ⟨n+gs.length,by simp,?_⟩)⟩
    · intro t ht
      change t∈gs++[g] at ht
      rcases List.mem_append.mp ht with old|new
      · exact m t old
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨ao,by simp [g]⟩
    · intro x
      apply (ev x).trans
      unfold rd
      rw [wf_snoc]
      have len : (wf gs (List.ofFn x)).length=n+gs.length := by simp [wf_len]
      rw [←len,getD_snoc_eq]
      rfl
  rcases op with rfl|rfl
  · apply add .and (Or.inl rfl)
    intro x
    simp [GateOp.eval,ai x,bj x]
  · apply add .or (Or.inr rfl)
    intro x
    simp [GateOp.eval,ai x,bj x]
end Bank18862
namespace Bank18862
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem compile {n : Nat} (L : List (Term n)) (h : legal L) :
    ∃ gs, good gs ∧ gs.length ≤ L.length ∧ ∀ A∈avail L, repr gs A := by
  classical
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨[],?_,by simp,?_⟩
    · intro g hg
      cases hg
    · intro A hA
      exact raw (by simpa [avail] using hA)
  | append_singleton L T ih =>
    have pre : legal L := by
      intro i S atI
      have hi := (List.getElem?_eq_some_iff.mp atI).1
      have w := h i S ((List.getElem?_append_left hi).trans atI)
      rwa [List.take_append_of_le_length hi.le] at w
    obtain ⟨gs,mg,cg,all⟩ := ih pre
    obtain ⟨A,hA,B,hB,eq⟩ := h L.length T (by simp)
    rw [List.take_append_length] at hA hB
    obtain ⟨gs',mg',cost,preserve,new⟩ := synth mg (all A hA) (all B hB) eq
    refine ⟨gs',mg',by simp; omega,?_⟩
    intro S hS
    rcases hS with hbase|hL
    · exact preserve S (all S (Or.inl hbase))
    · have hm : S∈L++[T] := List.mem_toFinset.mp (Finset.mem_coe.mp hL)
      rcases List.mem_append.mp hm with old|last
      · exact preserve S (all S (Or.inr (by simpa using old)))
      · simpa only [List.mem_singleton.mp last] using new

def target : Term 26 := {x | ∃ p l : Fin 13, (p.val+l.val)%13 ∈ ([0,1,3,9] : List Nat) ∧
  x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true}

def tapAnd (gs : List Gate) (o : List Nat) (x : Row 26) :=
  GateOp.and.eval (o.map (fun i => rd gs i x))

theorem asPort {gs : List Gate} {A : Term 26} {x : Row 26} (r : repr gs A) (h : x∈A) :
    ∃ a : List Nat, a.length≤1 ∧ ∀ z, z∈A ↔ tapAnd gs a z=true := by
  rcases r with rfl|rfl|⟨i,hi,eq⟩
  · exact False.elim h
  · exact ⟨[],by decide,fun _ => by simp [tapAnd,GateOp.eval]⟩
  · exact ⟨[i],by simp,fun z => by simpa [tapAnd,GateOp.eval] using eq z⟩

theorem convert {L : List (Term 26)} (h : legal L) {A B} (ha : A∈avail L) (hb : B∈avail L)
    (eq : A∩B = target) :
    ∃ (gs : List Gate) (o : List Nat), good gs ∧ gs.length≤L.length ∧ o.length≤2 ∧
      ∀ x, tapAnd gs o x=true ↔ x∈target := by
  obtain ⟨gs,mg,cg,all⟩ := compile L h
  let z : Row 26 := fun _ => true
  have zz : z∈A∩B := by
    rw [eq]
    exact ⟨0,0,by decide,rfl,rfl⟩
  obtain ⟨a,la,aa⟩ := asPort (all _ ha) zz.1
  obtain ⟨b,lb,bb⟩ := asPort (all _ hb) zz.2
  refine ⟨gs,a++b,mg,cg,by simp; omega,?_⟩
  intro x
  rw [←eq]
  change tapAnd gs (a++b) x=true ↔ x∈A ∧ x∈B
  rw [aa x,bb x]
  simp [tapAnd,GateOp.eval]
end Bank18862

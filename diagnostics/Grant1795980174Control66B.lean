import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_7870.Control
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Term := List (Fin 26)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 26 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 26 → Bool) (a b : Form) :
    value x (prod a b) = (value x a && value x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [value,prod,List.any_eq_true,List.mem_flatMap,List.mem_map,List.all_append,Bool.and_eq_true]
  constructor
  · rintro ⟨t,⟨u,hu,v,hv,rfl⟩,h⟩
    have both : u.all x = true ∧ v.all x = true := by simpa only [List.all_append,Bool.and_eq_true] using h
    obtain ⟨h1,h2⟩ := both
    exact ⟨⟨u,hu,h1⟩,v,hv,h2⟩
  · rintro ⟨⟨u,hu,h1⟩,v,hv,h2⟩
    exact ⟨u++v,⟨u,hu,v,hv,rfl⟩,by simp [h1,h2]⟩

def gate (i : Instr) : Gate := ⟨if i.1 then .or else .and,[i.2.1,i.2.2]⟩
def produce (A : List Form) (i : Instr) : List Form :=
  let a := A.getD i.2.1 []
  let b := A.getD i.2.2 []
  A ++ [if i.1 then a++b else prod a b]
def sem (x : Fin 26 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 26 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 26 → Bool) (s : List Instr) (A : List Form) :
    (s.map gate).foldl (fun w (g : Gate) => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
       (sem x A) = sem x (s.foldl produce A) := by
  induction s generalizing A with
  | nil => rfl
  | cons i s ih =>
    rcases i with ⟨b,a,c⟩
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,←ih (produce A (b,a,c))]
    congr 1
    cases b <;> simp [produce,gate,sem,List.map_append,GateOp.eval,value,prod_value,List.any_append,get_sem]
    · change ((A[a]?.map (value x)).getD false && (A[c]?.map (value x)).getD false) =
          value x (prod (A[a]?.getD []) (A[c]?.getD []))
      rw [prod_value]
      cases A[a]? <;> cases A[c]? <;> rfl
    · change ((A[a]?.map (value x)).getD false || (A[c]?.map (value x)).getD false) =
          (value x (A[a]?.getD []) || value x (A[c]?.getD []))
      cases A[a]? <;> cases A[c]? <;> rfl
def layout : List Instr := [(true,1,2), (true,28,4), (true,29,10), (false,14,30), (true,2,3), (true,32,5), (true,33,11), (false,15,34), (true,3,4), (true,36,6), (true,37,12), (false,16,38), (true,4,5), (true,40,7), (true,41,0), (false,17,42), (true,5,6), (true,44,8), (true,45,1), (false,18,46), (true,6,7), (true,48,9), (true,49,2), (false,19,50), (true,7,8), (true,52,10), (true,53,3), (false,20,54), (true,8,9), (true,56,11), (true,57,4), (false,21,58), (true,9,10), (true,60,12), (true,61,5), (false,22,62), (true,10,11), (true,64,0), (true,65,6), (false,23,66), (true,11,12), (true,68,1), (true,69,7), (false,24,70), (true,12,0), (true,72,2), (true,73,8), (false,25,74), (true,31,35), (true,76,39), (true,77,43), (true,78,47), (true,79,51), (true,80,55), (true,81,59), (true,82,63), (true,83,67), (true,84,71), (true,85,75), (true,0,1), (true,87,3), (true,88,9)]

def C : Circuit := ⟨layout.map gate,86⟩
def S : Finset (ℕ×ℕ) := {(86,89),(86,13)}
def raw : List Form := (List.finRange 26).map (fun i => [[i]]) ++ [[[]],[]]
def form (k : Nat) := (layout.foldl produce raw).getD k []
def W (w : ℕ) (x : Fin 26 → Bool) := (C.wires (List.ofFn x ++ [true,false])).getD w false
theorem read_form (x : Fin 26 → Bool) (k : Nat) : W k x = value x (form k) := by
  have h : sem x raw = List.ofFn x ++ [true,false] := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold W Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k
abbrev V := Fin 13
abbrev Coord := Fin 26
abbrev pt (p : V) : Coord := Fin.castAdd 13 p
abbrev ln (l : V) : Coord := Fin.natAdd 13 l
def offs : Finset V := {0,1,3,9}
def Inc (p l : V) : Prop := ∃ a ∈ offs, p = l+a
instance (p l : V) : Decidable (Inc p l) := by unfold Inc; infer_instance
def Avoid (S : Finset V) (l : V) := ∀ p ∈ S, ¬ Inc p l
instance (S : Finset V) (l : V) : Decidable (Avoid S l) := by unfold Avoid; infer_instance
def Closed (S : Finset V) := ∀ p ∉ S, ∃ l, Avoid S l ∧ Inc p l
def frame (S : Finset V) (i : Coord) : Bool :=
  decide ((∃ p ∈ S, i=pt p) ∨ ∃ l, i=ln l ∧ Avoid S l)
def pos (p l : V) (i : Coord) : Bool := decide (i=pt p ∨ i=ln l)
theorem parts : ∀ i : Coord, (∃ p, i=pt p) ∨ ∃ l, i=ln l := by decide
theorem disj : ∀ p l : V, pt p ≠ ln l := by decide
theorem pp : ∀ p q : V, pt p=pt q → p=q := by decide
theorem ll : ∀ p q : V, ln p=ln q → p=q := by decide

theorem frame_pt (S : Finset V) (p : V) : frame S (pt p)=true ↔ p∈S := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,e⟩|⟨l,e,_⟩)
    · exact (pp _ _ e) ▸ hq
    · exact (disj _ _ e).elim
  · exact fun h => Or.inl ⟨p,h,rfl⟩
theorem frame_ln (S : Finset V) (l : V) : frame S (ln l)=true ↔ Avoid S l := by
  simp only [frame,decide_eq_true_eq]
  constructor
  · rintro (⟨p,_,e⟩|⟨k,e,h⟩)
    · exact (disj _ _ e.symm).elim
    · exact (ll _ _ e) ▸ h
  · exact fun h => Or.inr ⟨l,rfl,h⟩

def Kind (u : Finset V) := Closed u ∧ ((∃ l, ∀ x∈u, Inc x l) ∨ ∃ p, ∀ l, Avoid u l → Inc p l)
instance (u : Finset V) : Decidable (Kind u) := by unfold Kind Closed; infer_instance

def fterm (p l : V) : Term := [ln l,pt p]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem fields :
    ((form 86).all fun t => decide (∃ p l : V, Inc p l ∧ t=fterm p l))=true ∧
    ((form 89).all fun t => decide (∃ p : V, Inc p 0 ∧ t=[pt p]))=true ∧
    form 13=[[ln 0]] := by decide +kernel
theorem offr (A : Finset V) : W 86 (frame A)=false := by
  apply Bool.eq_false_iff.mpr
  rw [read_form]
  intro hv
  obtain ⟨t,ht,v⟩ := List.any_eq_true.mp hv
  obtain ⟨p,l,inc,rfl⟩ := of_decide_eq_true (List.all_eq_true.mp fields.1 t ht)
  have val : frame A (ln l)=true ∧ frame A (pt p)=true := by simpa only [fterm,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] using v
  exact (frame_ln A l).mp val.1 p ((frame_pt A p).mp val.2) inc
theorem opposite (A : Finset V) : W 13 (frame A)=false ∨ W 89 (frame A)=false := by
  by_cases f : W 13 (frame A)=true
  · right
    rw [read_form,fields.2.2] at f
    have lv : frame A (ln 0)=true := by simpa [value] using f
    apply Bool.eq_false_iff.mpr
    rw [read_form]
    intro hv
    obtain ⟨t,ht,v⟩ := List.any_eq_true.mp hv
    obtain ⟨p,inc,rfl⟩ := of_decide_eq_true (List.all_eq_true.mp fields.2.1 t ht)
    have hp : frame A (pt p)=true := by simpa using v
    exact (frame_ln A 0).mp lv p ((frame_pt A p).mp hp) inc
  · exact Or.inl (Bool.eq_false_iff.mpr f)
def accepts (w : ℕ) := ∀ p l : V, Inc p l → W w (pos p l)=true
def accepts2 (z : ℕ×ℕ) := ∀ p l : V, Inc p l → (W z.1 (pos p l)||W z.2 (pos p l))=true
def rejects (T : Finset (ℕ×ℕ)) := ∀ A, Kind A → ∃ z∈T, ¬(W z.1 (frame A)||W z.2 (frame A))=true
attribute [local instance] PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem data : C.size=62 ∧ Monotone2 C ∧ S.card=2 ∧
     {i∈Finset.range C.size | (PEqualNP.MetaComplexity.NestedCover.gateAt C i).op.eval [false,true]=true}.card=50 := by
  refine ⟨rfl, (by decide +kernel : ∀ g∈C.gates,(g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2),?_⟩
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem good : ∀ z∈S, accepts2 z ∧ ¬ accepts z.1 ∧ ¬ accepts z.2 := by
  unfold accepts accepts2
  decide +kernel
theorem off : rejects S := by
  intro A _
  rcases opposite A with h|h
  · exact ⟨(86,13),by decide,by simp [offr A,h]⟩
  · exact ⟨(86,89),by decide,by simp [offr A,h]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem extreme : Kind ∅ ∧ Kind Finset.univ ∧
  W 13 (frame ∅)=true ∧ W 89 (frame Finset.univ)=true := by decide +kernel
theorem minimal : ∀ z∈S, ¬ rejects (S.erase z) := by
  intro z hz hh
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · obtain ⟨e,he,miss⟩ := hh ∅ extreme.1
    have eq : e=(86,13) := by simpa [S] using he
    subst e
    simp [extreme.2.2.1] at miss
  · obtain ⟨e,he,miss⟩ := hh Finset.univ extreme.2.1
    have eq : e=(86,89) := by simp [S] at he;tauto
    subst e
    simp [extreme.2.2.2] at miss
end PEqualNP.Outside.L_meta_7870.Control

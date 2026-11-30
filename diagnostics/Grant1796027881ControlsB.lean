import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18974
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev V := Fin 13
abbrev A := Finset V
def seeds : List Nat := [67117057,67239937,67100672,25018369,7962627,24444933,7405575,6815755,23330829,5799955,22282261,21757977,19988517,19415081,6619269,2179233]
def units : List V := [1,3,9]
def I (p l:V) : Prop := ∃ d∈([0,1,3,9]:List V), p=l+d
instance (p l:V) : Decidable (I p l) := by unfold I;infer_instance
def inputs (P L:A) : Fin 26 → Bool := Fin.append (fun i=>decide (i∈P)) (fun j=>decide (j∈L))
def sample (r:Nat) (a b:V) (q:Bool):Fin 26→Bool :=
  let P := fun i : V => r.testBit (a*i+b).val
  let L := fun i : V => r.testBit ((a*i+b).val+13)
  if q=true then Fin.append (fun i => L (-i)) (fun i => P (-i)) else Fin.append P L
def tested (C:Circuit) := ∀ r∈seeds, ∀ a∈units, ∀ (b:V) (q:Bool), circuitFun 26 C (sample r a b q)=r.testBit 26
def actual (v:Fin 26→Bool) := decide (∃ p l:V,I p l ∧ v (Fin.castAdd 13 p)=true ∧ v (Fin.natAdd 13 l)=true)
def complete (C:Circuit) := ∀ v, circuitFun 26 C v = actual v
def avoid (P:A) := Finset.univ.filter (fun l => ∀ p∈P, ¬ I p l)
def avoidR (L:A) := Finset.univ.filter (fun p => ∀ l∈L, ¬ I p l)
def boundary (C:Circuit) :=
 (∀ p l:V, I p l → circuitFun 26 C (inputs {p} {l})=true) ∧
 (∀ P:A, P.card≤3 → circuitFun 26 C (inputs P (avoid P))=false) ∧
 (∀ L:A, L.card≤3 → circuitFun 26 C (inputs (avoidR L) L)=false)
abbrev Prog := List (Bool × Nat × Nat)
abbrev Dnf := Finset (Finset (Fin 26))
def gate (q:Bool×Nat×Nat):Gate := ⟨if q.1 then .and else .or,[q.2.1,q.2.2]⟩
def circ (P:Prog):Circuit := ⟨P.map gate,25+P.length⟩
def sat (x:Fin 26→Bool) (d:Dnf) : Bool := decide (∃s∈d,∀i∈s,x i=true)
def times (a b:Dnf) : Dnf := a.biUnion (fun p=>b.image (fun q=>p∪q))
theorem timesSat (x:Fin 26→Bool) (a b:Dnf) : sat x (times a b)= (sat x a && sat x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨s,h,hs⟩
    obtain ⟨p,pa,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q,qb,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨p,pa,fun i hi=>hs i (Finset.mem_union_left _ hi)⟩,⟨q,qb,fun i hi=>hs i (Finset.mem_union_right _ hi)⟩⟩
  · rintro ⟨⟨p,pa,pX⟩,⟨q,qb,qX⟩⟩
    refine ⟨p∪q, Finset.mem_biUnion.mpr ⟨p,pa,Finset.mem_image.mpr ⟨q,qb,rfl⟩⟩,?_⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (pX i) (qX i)
theorem unionSat (x:Fin 26→Bool) (a b:Dnf) : sat x (a∪b)=(sat x a || sat x b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat,decide_eq_true_eq,Bool.or_eq_true,Finset.mem_union]
  aesop
def atom : List Dnf := List.ofFn (fun i:Fin 26 => {{i}})
def step (w:List Dnf) (q:Bool×Nat×Nat) : List Dnf := w ++ [if q.1 then times (w.getD q.2.1 ∅) (w.getD q.2.2 ∅) else (w.getD q.2.1 ∅)∪(w.getD q.2.2 ∅)]
def readD (P:Prog) := (P.foldl step atom).getD (25+P.length) ∅
theorem fetch (x:Fin 26→Bool) (w:List Dnf) (i:Nat) : (w.map (sat x)).getD i false=sat x (w.getD i ∅) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? with
  | none=>simp [sat]
  | some d=>rfl
theorem sound (x:Fin 26→Bool) (P:Prog) : circuitFun 26 (circ P) x=sat x (readD P) := by
  let st (w:List Bool) (g:Gate) := w++[g.op.eval (g.inputs.map (fun j=>w.getD j false))]
  have one (q:Bool×Nat×Nat) (w:List Dnf) : (step w q).map (sat x)=st (w.map (sat x)) (gate q) := by
    rcases q with ⟨b,i,j⟩
    cases b <;> simp [step,st,gate,GateOp.eval,timesSat,unionSat] <;> cases hi : w[i]? <;> cases hj : w[j]? <;> simp [hi,hj,sat]
  have many (qs:Prog) (w:List Dnf) : (qs.foldl step w).map (sat x)=(qs.map gate).foldl st (w.map (sat x)) := by
    induction qs generalizing w with
    | nil=>rfl
    | cons a as ih=>simp only [List.foldl_cons,List.map_cons,ih,one]
  have inp : atom.map (sat x)=List.ofFn x := by
    apply List.ext_getElem <;> simp [atom,sat]
  change ((P.map gate).foldl st (List.ofFn x)).getD (25+P.length) false = _
  rw [←inp,←many,fetch]
  rfl
def terms (drop:V→V→Bool) : Dnf := Finset.univ.biUnion fun p:V =>
  ((Finset.univ:Finset V).filter (fun l=>I p l ∧ drop p l=false)).image fun (l:V)=>({Fin.castAdd 13 p,Fin.natAdd 13 l} : Finset (Fin 26))
theorem termsSat (x:Fin 26→Bool) (drop:V→V→Bool): sat x (terms drop)=decide (∃ p l:V,
    I p l ∧ drop p l=false ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sat,decide_eq_true_eq,terms,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,
    Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨s,⟨p,l,⟨ed,hd⟩,rfl⟩,h⟩
    exact ⟨p,l,ed,hd,h _ (Finset.mem_insert_self _ _),h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro ⟨p,l,ed,hd,hp,hl⟩
    refine ⟨{Fin.castAdd 13 p,Fin.natAdd 13 l},⟨p,l,⟨ed,hd⟩,rfl⟩,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hp
    · rcases Finset.mem_singleton.mp hi with rfl
      exact hl
theorem physical (P:Prog):Monotone2 (circ P) := by
  intro g hg
  obtain ⟨⟨b,i,j⟩,_,rfl⟩ := List.mem_map.mp hg
  cases b <;> simp [gate]
def p64 : Prog := [(false,0,1), (false,26,3), (false,27,9), (true,28,13), (false,1,2), (false,30,4), (false,31,10), (true,32,14), (false,2,3), (false,34,5), (false,35,11), (true,36,15), (false,3,4), (false,38,6), (false,39,12), (true,40,16), (false,4,5), (false,42,7), (false,43,0), (true,44,17), (false,5,6), (false,46,8), (false,47,1), (true,48,18), (false,6,7), (false,50,9), (false,51,2), (true,52,19), (false,7,8), (false,54,10), (false,55,3), (true,56,20), (false,8,9), (false,58,11), (false,59,4), (true,60,21), (false,9,10), (false,62,12), (false,63,5), (true,64,22), (false,10,11), (false,66,0), (false,67,6), (true,68,23), (false,11,12), (false,70,1), (false,71,7), (true,72,24), (false,12,0), (false,74,2), (false,75,8), (true,76,25), (false,29,33), (false,78,37), (false,79,41), (false,80,45), (false,81,49), (false,82,53), (false,83,57), (false,84,61), (false,85,65), (false,86,69), (false,87,73), (false,88,77)]
def cut64 (p l:V):Bool := false
theorem bank64 : readD p64=terms cut64 := by decide +kernel
def p63 : Prog := [(false,1,3), (false,26,9), (true,27,13), (false,1,2), (false,29,4), (false,30,10), (true,31,14), (false,2,3), (false,33,5), (false,34,11), (true,35,15), (false,3,4), (false,37,6), (false,38,12), (true,39,16), (false,4,5), (false,41,7), (false,42,0), (true,43,17), (false,5,6), (false,45,8), (false,46,1), (true,47,18), (false,6,7), (false,49,9), (false,50,2), (true,51,19), (false,7,8), (false,53,10), (false,54,3), (true,55,20), (false,8,9), (false,57,11), (false,58,4), (true,59,21), (false,9,10), (false,61,12), (false,62,5), (true,63,22), (false,10,11), (false,65,0), (false,66,6), (true,67,23), (false,11,12), (false,69,1), (false,70,7), (true,71,24), (false,12,0), (false,73,2), (false,74,8), (true,75,25), (false,28,32), (false,77,36), (false,78,40), (false,79,44), (false,80,48), (false,81,52), (false,82,56), (false,83,60), (false,84,64), (false,85,68), (false,86,72), (false,87,76)]
def cut63 (p l:V):Bool := decide (p=0 ∧ l=0)
theorem bank63 : readD p63=terms cut63 := by decide +kernel
theorem full64 : ∃ C:Circuit, Monotone2 C ∧ C.size≤64 ∧ complete C := by
  refine ⟨circ p64,physical _,by decide,?_⟩
  intro x
  rw [sound,bank64,termsSat]
  simp [cut64,actual]
theorem near63 : ∃ C:Circuit, Monotone2 C ∧ C.size≤63 ∧ ∀ x:Fin 26→Bool,
    circuitFun 26 C x=decide (∃p l:V, I p l ∧ ¬(p=0 ∧ l=0) ∧ x (Fin.castAdd 13 p)=true ∧ x (Fin.natAdd 13 l)=true) := by
  refine ⟨circ p63,physical _,by decide,?_⟩
  intro x
  rw [sound,bank63,termsSat]
  simp [cut63]
end PEqualNP.Outside.L_meta_18974

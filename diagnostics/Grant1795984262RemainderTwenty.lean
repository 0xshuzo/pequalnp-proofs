import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18619.Suffix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Term := List (Fin 27)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 27 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 27 → Bool) (a b : Form) :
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
def sem (x : Fin 27 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 27 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 27 → Bool) (s : List Instr) (A : List Form) :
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
def layout : List Instr := [(true,13,14),(true,27,18),(true,28,24),(false,1,29),(true,14,15),(true,31,19),(true,32,25),(false,2,33),(true,14,16),(true,35,17),(true,36,21),(false,4,37),(true,14,20),(true,39,22),(true,40,23),(false,10,41),(true,26,30),(true,43,34),(true,44,38),(true,45,42)]
def C : Circuit := ⟨layout.map gate,46⟩
def raw : List Form := (List.finRange 27).map (fun i => [[i]])
def form (k : Nat) := (layout.foldl produce raw).getD k []
theorem read_form (x : Fin 27 → Bool) (k : Nat) :
    (C.wires (List.ofFn x)).getD k false = value x (form k) := by
  have h : sem x raw = List.ofFn x := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k


def inc (p l : Fin 13) := p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9
def proj (p : Fin 26) : Fin 27 := ⟨p.val,by omega⟩
def pair (p l : Fin 13) : Term := [proj (Fin.castAdd 13 p),proj (Fin.natAdd 13 l)]
def off (p l : Fin 13) := p∈([1,2,4,10] : List (Fin 13)) ∧ inc p l
instance (p l : Fin 13) : Decidable (off p l) := by unfold off inc;infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem labels (t : Term) : t∈form 46 ↔ t=[26] ∨ ∃p l,off p l ∧ t=pair p l := by
  have f : (form 46).all (fun t => decide (t=[26] ∨ ∃p l,off p l ∧ t=pair p l))=true := by decide +kernel
  have r : ∀ p l,off p l → pair p l∈form 46 := by decide +kernel
  constructor
  · intro h;exact of_decide_eq_true (List.all_eq_true.mp f t h)
  · rintro (rfl | ⟨p,l,h,rfl⟩)
    · decide +kernel
    · exact r p l h
theorem exactEval (x : Fin 27 → Bool) :
    C.eval (List.ofFn x)=true ↔ x 26=true ∨
      ∃p l,off p l ∧ x (proj (Fin.castAdd 13 p))=true ∧ x (proj (Fin.natAdd 13 l))=true := by
  change (C.wires (List.ofFn x)).getD 46 false=true ↔ _
  rw [read_form]
  change (form 46).any (fun t=>t.all x)=true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,ht,hx⟩
    rcases (labels t).mp ht with rfl|⟨p,l,h,rfl⟩
    · exact Or.inl (by simpa using hx)
    · exact Or.inr ⟨p,l,h,by simpa [pair] using hx⟩
  · rintro (h|⟨p,l,e,hp,hl⟩)
    · exact ⟨[26],(labels _).mpr (Or.inl rfl),by simp [h]⟩
    · exact ⟨pair p l,(labels _).mpr (Or.inr ⟨p,l,e,rfl⟩),by simp [pair,hp,hl]⟩
end PEqualNP.Outside.L_meta_18619.Suffix

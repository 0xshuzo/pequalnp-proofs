import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18619.Upper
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
def layout : List Instr := [(true,13,17),(true,27,23),(true,28,25),(false,0,29),(true,13,15),(true,31,16),(true,32,20),(false,3,33),(true,15,17),(true,35,18),(true,36,22),(false,5,37),(true,16,18),(true,39,19),(true,40,23),(false,6,41),(true,17,19),(true,43,20),(true,44,24),(false,7,45),(true,18,20),(true,47,21),(true,48,25),(false,8,49),(true,13,19),(true,51,21),(true,52,22),(false,9,53),(true,15,21),(true,55,23),(true,56,24),(false,11,57),(true,16,22),(true,59,24),(true,60,25),(false,12,61),(true,30,34),(true,63,38),(true,64,42),(true,65,46),(true,66,50),(true,67,54),(true,68,58),(true,69,62)]
def C : Circuit := ⟨layout.map gate,70⟩

def raw : List Form := (List.finRange 26).map (fun i => [[i]]) ++ [[[(1:Fin 26)], [2]]]
def input (x : Fin 26 → Bool) := List.ofFn x ++ [x 1 || x 2]
def form := (layout.foldl produce raw).getD 70 []
theorem readform (x : Fin 26 → Bool) : C.eval (input x) = value x form := by
  have h : sem x raw = input x := by simp [sem,raw,value,List.finRange,List.map_ofFn,input]
  change (C.wires (input x)).getD 70 false = _
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ 70
def flag (p l : Fin 13) : Prop :=
  p∈([0,3,5,6,7,8,9,11,12]:List (Fin 13)) ∧ l≠1 ∧ (p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9)
instance (p l : Fin 13) : Decidable (flag p l) := by unfold flag;infer_instance
def pair (p l : Fin 13) : Term := [Fin.castAdd 13 p,Fin.natAdd 13 l]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem flags (t : Term) : t∈form ↔ ∃p l, flag p l ∧ t=pair p l := by
  have h : form.all (fun t => decide (∃p l, flag p l ∧ t=pair p l))=true := by decide +kernel
  have b : ∀p l,flag p l → pair p l ∈ form := by decide +kernel
  constructor
  · intro ht; exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  · rintro ⟨p,l,hp,rfl⟩; exact b p l hp
theorem upper : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (44 : ℕ) ∧ (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size ∧ PEqualNP.TopForm.IsAO2 (27 : ℕ) x1 ∧ (∀ x2 ∈ x1.gates, x2.inputs.Nodup) ∧ ∀ (x2 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x2 ++ [x2 (1 : Fin (26 : ℕ)) || x2 (2 : Fin (26 : ℕ))]) = Bool.true ↔ ∃ (x3 : Fin (13 : ℕ)) (x4 : Fin (13 : ℕ)), x3 ∈ [(0 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (5 : Fin (13 : ℕ)), (6 : Fin (13 : ℕ)), (7 : Fin (13 : ℕ)), (8 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ)), (11 : Fin (13 : ℕ)), (12 : Fin (13 : ℕ))] ∧ x4 ≠ (1 : Fin (13 : ℕ)) ∧ (x3 = x4 ∨ x3 = x4 + (1 : Fin (13 : ℕ)) ∨ x3 = x4 + (3 : Fin (13 : ℕ)) ∨ x3 = x4 + (9 : Fin (13 : ℕ))) ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true) := by
  refine ⟨C,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro x
  change C.eval (input x)=true ↔ _
  rw [readform]
  change form.any (fun t=>t.all x)=true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,ht,hx⟩
    obtain ⟨p,l,⟨hp,hl,hh⟩,rfl⟩ := (flags t).mp ht
    simp only [pair,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hx
    exact ⟨p,l,hp,hl,hh,hx⟩
  · rintro ⟨p,l,hp,hl,hh,ha,hb⟩
    exact ⟨pair p l,(flags _).mpr ⟨p,l,⟨hp,hl,hh⟩,rfl⟩,by simpa only [pair,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] using And.intro ha hb⟩
end PEqualNP.Outside.L_meta_18619.Upper

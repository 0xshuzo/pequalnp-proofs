import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18847.Affine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Term := List (Fin 21)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 21 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 21 → Bool) (a b : Form) :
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
def sem (x : Fin 21 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 21 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 21 → Bool) (s : List Instr) (A : List Form) :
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
def layout : List Instr := [(true,9,15),(true,21,19),(true,22,20),(false,0,23),(true,13,17),(true,25,18),(true,26,20),(false,1,27),(true,12,16),(true,29,17),(true,30,19),(false,2,31),(true,11,15),(true,33,16),(true,34,18),(false,3,35),(true,10,14),(true,37,15),(true,38,17),(false,4,39),(true,9,13),(true,41,14),(true,42,16),(false,5,43),(true,11,12),(true,45,14),(true,46,20),(false,6,47),(true,10,11),(true,49,13),(true,50,19),(false,7,51),(true,9,10),(true,53,12),(true,54,18),(false,8,55),(true,24,28),(true,57,32),(true,58,36),(true,59,40),(true,60,44),(true,61,48),(true,62,52),(true,63,56)]
def C : Circuit := ⟨layout.map gate,64⟩
def raw : List Form := (List.finRange 21).map (fun i => [[i]])
def form (k : Nat) := (layout.foldl produce raw).getD k []
theorem read_form (x : Fin 21 → Bool) (k : Nat) :
    (C.wires (List.ofFn x)).getD k false = value x (form k) := by
  have h : sem x raw = List.ofFn x := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k

def labels : List (Fin 26) := [2,4,5,6,7,8,10,11,12,14,15,16,17,18,19,20,21,22,23,24,25]
def pick (i : Fin 21) : Fin 26 := labels.getD i.val 0
def ap (p : Fin 13) : Fin 21 := ([0,0,0,0,1,2,3,4,5,0,6,7,8] : List (Fin 21)).getD p.val 0
def bl (p : Fin 13) : Fin 21 := ([0,9,10,11,12,13,14,15,16,17,18,19,20] : List (Fin 21)).getD p.val 0

def good (p : Fin 13) : Prop := p.val ∉ ([0,1,3,9] : List ℕ)
def inc (p l : Fin 13) : Prop := (p.val+l.val)%13 ∈ ([0,1,3,9] : List ℕ)
instance (p : Fin 13) : Decidable (good p) := by unfold good;infer_instance
instance (p l : Fin 13) : Decidable (inc p l) := by unfold inc;infer_instance
def board (s t : Finset (Fin 13)) (q : Fin 26) : Bool :=
  if q.val<13 then decide (Fin.ofNat 13 q.val ∈ s) else decide (Fin.ofNat 13 q.val ∈ t)
def desired (s t : Finset (Fin 13)) : Prop :=
  ∃ p ∈ s, good p ∧ ∃ l ∈ t, inc p l
theorem listed : List.ofFn pick = labels := by decide +kernel
theorem asInput (x : Fin 26 → Bool) :
    List.ofFn (fun k => x (pick k)) = labels.map x := by
  rw [← listed, List.map_ofFn] <;> rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem flags (t : Term) : t ∈ form 64 ↔ ∃ p l : Fin 13, good p ∧ inc p l ∧ t=[ap p,bl l] := by
  have h : (form 64).all (fun t => decide (∃ p l : Fin 13, good p ∧ inc p l ∧ t=[ap p,bl l])) = true := by decide +kernel
  have back : ∀ p l : Fin 13, good p → inc p l → [ap p,bl l] ∈ form 64 := by decide +kernel
  constructor
  · intro ht
    exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  · rintro ⟨p,l,hp,hl,rfl⟩
    exact back p l hp hl
theorem coordinates : ∀ p l : Fin 13, good p → inc p l →
    (pick (ap p)).val<13 ∧ Fin.ofNat 13 (pick (ap p)).val=p ∧
    ¬ (pick (bl l)).val<13 ∧ Fin.ofNat 13 (pick (bl l)).val=l := by decide +kernel
theorem exactEval (s t : Finset (Fin 13)) :
    C.eval (labels.map (board s t))=true ↔ desired s t := by
  rw [← asInput]
  change (C.wires (List.ofFn _)).getD 64 false=true ↔ _
  rw [read_form]
  change (form 64).any (fun u => u.all (fun k => board s t (pick k)))=true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨p,l,hp,he,rfl⟩ := (flags u).mp hu
    obtain ⟨q1,q2,q3,q4⟩ := coordinates p l hp he
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,board,if_pos q1,if_neg q3,q2,q4,decide_eq_true_eq] at hx
    exact ⟨p,hx.1,hp,l,hx.2,he⟩
  · rintro ⟨p,hps,hp,l,hlt,he⟩
    obtain ⟨q1,q2,q3,q4⟩ := coordinates p l hp he
    refine ⟨[ap p,bl l],(flags _).mpr ⟨p,l,hp,he,rfl⟩,?_⟩
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,board,if_pos q1,if_neg q3,q2,q4,decide_eq_true_eq]
    exact ⟨hps,hlt⟩
theorem upper : (have x1 : List (Fin (26 : ℕ)) := [(2 : Fin (26 : ℕ)), (4 : Fin (26 : ℕ)), (5 : Fin (26 : ℕ)), (6 : Fin (26 : ℕ)), (7 : Fin (26 : ℕ)), (8 : Fin (26 : ℕ)), (10 : Fin (26 : ℕ)), (11 : Fin (26 : ℕ)), (12 : Fin (26 : ℕ)), (14 : Fin (26 : ℕ)), (15 : Fin (26 : ℕ)), (16 : Fin (26 : ℕ)), (17 : Fin (26 : ℕ)), (18 : Fin (26 : ℕ)), (19 : Fin (26 : ℕ)), (20 : Fin (26 : ℕ)), (21 : Fin (26 : ℕ)), (22 : Fin (26 : ℕ)), (23 : Fin (26 : ℕ)), (24 : Fin (26 : ℕ)), (25 : Fin (26 : ℕ))]; have x2 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → Fin (26 : ℕ) → Bool := fun (x2 x3 : Finset (Fin (13 : ℕ))) (x4 : Fin (26 : ℕ)) => if ↑x4 < (13 : ℕ) then Decidable.decide (Fin.ofNat (13 : ℕ) ↑x4 ∈ x2) else Decidable.decide (Fin.ofNat (13 : ℕ) ↑x4 ∈ x3); have x3 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x3 x4 : Fin (13 : ℕ)) => (↑x3 + ↑x4) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)]; ∃ (x4 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x4 ∧ x4.size ≤ (44 : ℕ) ∧ x4.output < (21 : ℕ) + x4.size ∧ ∀ (x5 x6 : Finset (Fin (13 : ℕ))), x4.eval (List.map (x2 x5 x6) x1) = Bool.true ↔ ∃ x7 ∈ x5, ↑x7 ∉ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ ∃ x8 ∈ x6, x3 x7 x8) := by
  refine ⟨C, ?_,by decide,by decide,exactEval⟩
  intro g hg
  change g ∈ layout.map gate at hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  rcases i with ⟨b,a,c⟩
  cases b <;> simp [gate]
end PEqualNP.Outside.L_meta_18847.Affine

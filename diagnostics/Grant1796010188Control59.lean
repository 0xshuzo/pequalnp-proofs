import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18928.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
 abbrev Term := List (Fin 25)
abbrev Form := List Term
abbrev Instr := Bool × Nat × Nat
def prod (a b : Form) : Form := a.flatMap (fun u => b.map (u++·))
def value (x : Fin 25 → Bool) (a : Form) := a.any (fun u => u.all x)
theorem prod_value (x : Fin 25 → Bool) (a b : Form) :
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
def sem (x : Fin 25 → Bool) (A : List Form) := A.map (value x)
theorem get_sem (x : Fin 25 → Bool) (A : List Form) (k : Nat) :
    (sem x A).getD k false = value x (A.getD k []) := by
  simp only [sem,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases A[k]? <;> rfl
theorem eval_fold (x : Fin 25 → Bool) (s : List Instr) (A : List Form) :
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
def layout : List Instr := [(true,13,14), (true,25,18), (true,26,24), (false,1,27), (true,12,14), (true,29,15), (true,30,19), (false,2,31), (true,13,15), (true,33,16), (true,34,20), (false,3,35), (true,14,16), (true,37,17), (true,38,21), (false,4,39), (true,15,17), (true,41,18), (true,42,22), (false,5,43), (true,16,18), (true,45,19), (true,46,23), (false,6,47), (true,17,19), (true,49,20), (true,50,24), (false,7,51), (true,12,18), (true,53,20), (true,54,21), (false,8,55), (true,13,19), (true,57,21), (true,58,22), (false,9,59), (true,14,20), (true,61,22), (true,62,23), (false,10,63), (true,15,21), (true,65,23), (true,66,24), (false,11,67), (true,28,32), (true,69,36), (true,70,40), (true,71,44), (true,72,48), (true,73,52), (true,74,56), (true,75,60), (true,76,64), (true,77,68), (true,12,13), (true,79,17), (true,80,23), (true,78,0), (true,78,81)]
def C : Circuit := ⟨layout.map gate,82⟩
def raw : List Form := (List.finRange 25).map (fun i => [[i]])
def form (k : Nat) := (layout.foldl produce raw).getD k []
theorem read_form (x : Fin 25 → Bool) (k : Nat) :
    (C.wires (List.ofFn x)).getD k false = value x (form k) := by
  have h : sem x raw = List.ofFn x := by simp [sem,raw,value,List.finRange,List.map_ofFn]
  unfold Circuit.wires C
  rw [←h,eval_fold]
  exact get_sem x _ k



def Inc (p : Fin 12) (l : Fin 13) := p.succ=l ∨ p.succ=l+1 ∨ p.succ=l+3 ∨ p.succ=l+9
instance (p : Fin 12) (l : Fin 13) : Decidable (Inc p l) := by unfold Inc; infer_instance
def pt (p : Fin 12) := Fin.castAdd 13 p
def ln (l : Fin 13) := Fin.natAdd 12 l
def target (x : Fin 25 → Bool) := ∃ p l, Inc p l ∧ x (pt p)=true ∧ x (ln l)=true
def bg (x : Fin 25 → Bool) := ∃ p l, p≠0 ∧ Inc p l ∧ x (pt p)=true ∧ x (ln l)=true
def near (x : Fin 25 → Bool) := ∃ l, Inc 0 l ∧ x (ln l)=true
def W (w : Nat) (x : Fin 25 → Bool) := (C.wires (List.ofFn x)).getD w false
def one (a i : Fin 25) := decide (i=a)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
theorem bgCorrect (x : Fin 25 → Bool) : value x (form 78) = true ↔ bg x := by
  have f : (form 78).all (fun t => decide (∃ p l, p ≠ 0 ∧ Inc p l ∧ t = [pt p,ln l])) = true := by decide +kernel
  have b : ∀ p l, p ≠ 0 → Inc p l → [pt p,ln l] ∈ form 78 := by decide +kernel
  change (form 78).any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,ht,on⟩
    obtain ⟨p,l,p0,inc,rfl⟩ := of_decide_eq_true (List.all_eq_true.mp f t ht)
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at on
    exact ⟨p,l,p0,inc,on⟩
  · rintro ⟨p,l,p0,inc,xp,xl⟩
    exact ⟨_,b _ _ p0 inc,by simp [xp,xl]⟩
theorem nearCorrect (x : Fin 25 → Bool) : value x (form 81) = true ↔ near x := by
  have f : (form 81).all (fun t => decide (∃ l, Inc 0 l ∧ t=[ln l])) = true := by decide +kernel
  have b : ∀ l, Inc 0 l → [ln l] ∈ form 81 := by decide +kernel
  change (form 81).any _ = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t,ht,on⟩
    obtain ⟨l,e,rfl⟩ := of_decide_eq_true (List.all_eq_true.mp f t ht)
    exact ⟨l,e,by simpa using on⟩
  · rintro ⟨l,e,on⟩
    exact ⟨_,b l e,by simp [on]⟩
theorem full (x : Fin 25 → Bool) : (W 82 x && W 83 x)=true ↔ target x := by
  have p : form 82 = form 78 ++ [[pt 0]] := by decide +kernel
  have q : form 83 = form 78 ++ form 81 := by decide +kernel
  simp only [W,read_form,p,q,value,List.any_append,List.any_cons,List.any_nil,List.all_cons,List.all_nil,Bool.and_true,Bool.or_false,Bool.and_eq_true,Bool.or_eq_true]
  change (value x (form 78)=true ∨ x (pt 0)=true) ∧ (value x (form 78)=true ∨ value x (form 81)=true) ↔ target x
  rw [bgCorrect,nearCorrect]
  constructor
  · rintro ⟨h1,h2⟩
    have hbg : bg x → target x := fun ⟨r,l,_,e,xp,xl⟩ => ⟨r,l,e,xp,xl⟩
    rcases h1 with h|xp
    · exact hbg h
    rcases h2 with h|⟨l,e,xl⟩
    · exact hbg h
    · exact ⟨0,l,e,xp,xl⟩
  · rintro ⟨r,l,e,xp,xl⟩
    by_cases hr : r=0
    · subst r; exact ⟨Or.inr xp,Or.inr ⟨l,e,xl⟩⟩
    · exact ⟨Or.inl ⟨r,l,hr,e,xp,xl⟩,Or.inl ⟨r,l,hr,e,xp,xl⟩⟩
theorem control : C.size = 59 ∧ Monotone2 C ∧ (∀ x, (W 82 x && W 83 x)=true ↔ target x) ∧
    (∀ i : Fin 25, W 82 (one i) = true ↔ i = pt 0) ∧ (∃ i : Fin 25, W 83 (one i)=true) ∧
    (∀ i : Fin 25, W 83 (one i)=true → target fun z => decide (z=pt 0 ∨ z=i)) := by
  refine ⟨rfl,?_,full,?_,?_,?_⟩
  · intro g hg; change g ∈ layout.map gate at hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    cases h : i.1 <;> simp [gate,h]
  · decide +kernel
  · decide +kernel
  · unfold target Inc pt ln; decide +kernel
end PEqualNP.Outside.L_meta_18928.Upper

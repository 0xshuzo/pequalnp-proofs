import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171437_aux.Leading

/-- A monomial keeps every occurrence of a graph input, including repetitions. -/
abbrev Term (n : ℕ) := List (Fin n)
def holds {n} (x : Finset (Fin n)) (t : Term n) : Prop := ∀i∈t,i∈x

/-- For a monotone graph promise whose first positive layer has uniform weight r,
the least-degree component is exact if each required monomial has a squarefree derivation. -/
theorem minimum_part {n r : ℕ} (terms : Finset (Term n)) (target : Finset (Fin n)→Prop)
    (increasing : ∀x y,x⊆y → target x → target y)
    (frontier : ∀x,target x → ∃u,u⊆x ∧ u.card=r ∧ target u)
    (zero : ∀u,u.card<r → ¬∃t∈terms,holds u t)
    (onLayer : ∀u,u.card=r → ((∃t∈terms,holds u t) ↔ target u))
    (parse : ∀u,u.card=r → target u → ∃t∈terms,t.Nodup ∧ holds u t) :
    (∀t∈terms,r≤t.length) ∧
    ∀x,target x ↔ ∃t∈terms,t.length=r ∧ holds x t := by
  classical
  have sup (t : Term n) : holds t.toFinset t := by intro i hi;simpa using hi
  have card (t : Term n) (ht : t∈terms) : r≤t.toFinset.card := by
    by_contra h
    exact zero t.toFinset (by omega) ⟨t,ht,sup t⟩
  have le (t : Term n) : t.toFinset.card≤t.length := List.toFinset_card_le _
  refine ⟨fun t ht=>(card t ht).trans (le t),?_⟩
  intro x
  constructor
  · intro good
    obtain ⟨u,sub,sz,yes⟩:=frontier x good
    obtain ⟨t,ht,nd,fits⟩:=parse u sz yes
    have below : t.toFinset⊆u := by intro i hi;exact fits i (by simpa using hi)
    have exactSz := Finset.card_le_card below
    have len : t.toFinset.card=t.length := List.toFinset_card_of_nodup nd
    exact ⟨t,ht,by have:=card t ht;omega,fun i hi=>sub (fits i hi)⟩
  · rintro ⟨t,ht,len,inside⟩
    have sz : t.toFinset.card=r := by have:=card t ht;have:=le t;omega
    apply increasing t.toFinset x _ ((onLayer t.toFinset sz).mp ⟨t,ht,sup t⟩)
    intro i hi
    exact inside i (by simpa using hi)

def Good (B a x : ℕ) (s : Bool) : Prop := a≤x ∧ (s=true ↔ a<B ∧ x=a)

theorem and_rule {B a b x y : ℕ} {u v : Bool} (left : Good B a x u) (right : Good B b y v) :
    Good B (min B (a+b)) (min B (x+y)) (if a+b<B then u && v else false) := by
  rcases left with ⟨ax,lu⟩
  rcases right with ⟨by',lv⟩
  unfold Good
  constructor
  · omega
  · by_cases s:a+b<B
    · simp [s,lu,lv];omega
    · simp [s]

theorem or_rule {B a b x y : ℕ} {u v : Bool} (left : Good B a x u) (right : Good B b y v) :
    Good B (min a b) (min x y) (if a<b then u else if b<a then v else u || v) := by
  rcases left with ⟨ax,lu⟩
  rcases right with ⟨by',lv⟩
  unfold Good
  constructor
  · omega
  · rcases lt_trichotomy a b with h|h|h
    · simp [h,lu];omega
    · subst b;simp [lu,lv];omega
    · simp [h,show ¬a<b by omega,lv];omega

end PEqualNP.Outside.L_meta_171437_aux.Leading
namespace PEqualNP.Outside.L_meta_171437_aux.Tropical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_171437_aux.Leading

def isAnd : GateOp → Bool
  | .and => true
  | _ => false

def price (B : ℕ) (w : List ℕ) (g : Gate) : ℕ :=
  match g.inputs with
  | [] => if isAnd g.op then 0 else B
  | [i] => w.getD i B
  | i::j::_ => if isAnd g.op then min B (w.getD i B+w.getD j B) else min (w.getD i B) (w.getD j B)

def pick (B : ℕ) (w : List ℕ) (g : Gate) : Gate :=
  match g.inputs with
  | [] => g
  | [i] => ⟨.or,[i]⟩
  | i::j::_ =>
    let a:=w.getD i B
    let b:=w.getD j B
    if isAnd g.op then (if a+b<B then ⟨.and,[i,j]⟩ else ⟨.or,[]⟩)
    else if a<b then ⟨.or,[i]⟩ else if b<a then ⟨.or,[j]⟩ else ⟨.or,[i,j]⟩

def Legal (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2
def bit (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map (fun i=>w.getD i false))
def rel (B : ℕ) (w x : List ℕ) (z : List Bool) :=
  ∀i,Good B (w.getD i B) (x.getD i B) (z.getD i false)

theorem step {B : ℕ} (positive : 0<B) {w x : List ℕ} {z : List Bool} (same : rel B w x z)
    (g : Gate) (legal : Legal g) :
    Legal (pick B w g) ∧ Good B (price B w g) (price B x g) (bit z (pick B w g)) := by
  rcases g with ⟨o,t⟩
  rcases legal with ⟨ho,arity⟩
  change o=.and ∨ o=.or at ho
  change t.length≤2 at arity
  cases t with
  | nil =>
    rcases ho with rfl|rfl <;> simp [Legal,pick,bit,price,isAnd,Good,GateOp.eval,positive]
  | cons i t =>
    cases t with
    | nil =>
      rcases ho with rfl|rfl <;> simpa [Legal,pick,bit,price,isAnd,GateOp.eval] using same i
    | cons j tail =>
      cases tail with
      | nil =>
        rcases ho with rfl|rfl
        · have rule:=and_rule (same i) (same j)
          by_cases h:w.getD i B+w.getD j B<B <;> simpa [Legal,pick,price,isAnd,bit,h,GateOp.eval] using rule
        · have rule:=or_rule (same i) (same j)
          by_cases ij:w.getD i B<w.getD j B <;> by_cases ji:w.getD j B<w.getD i B <;>
            simpa [Legal,pick,price,isAnd,bit,ij,ji,GateOp.eval] using rule
      | cons k tail=>simp at arity

def endPrice (B : ℕ) (w : List ℕ) (gs : List Gate) :=
  gs.foldl (fun u g=>u++[price B u g]) w
def convert (B : ℕ) (w : List ℕ) : List Gate→List Gate
  | []=>[]
  | g::t=>pick B w g :: convert B (w++[price B w g]) t

theorem append_rel {B : ℕ} {w x : List ℕ} {z : List Bool} (wx : w.length=x.length)
    (wz : w.length=z.length) (same : rel B w x z) {a b : ℕ} {v : Bool} (new : Good B a b v) :
    rel B (w++[a]) (x++[b]) (z++[v]) := by
  intro i
  by_cases below:i<w.length
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_append,below,←wx,←wz] using same i
  · by_cases e:i=w.length
    · subst i;simpa [List.getD_eq_getElem?_getD,List.getElem?_append,←wx,←wz] using new
    · have dif:i-w.length≠0:=by omega
      simp [Good,List.getD_eq_getElem?_getD,List.getElem?_append,below,←wx,←wz,dif]

theorem loop {B : ℕ} (positive : 0<B) (gs : List Gate) (legal : ∀g∈gs,Legal g)
    (w x : List ℕ) (z : List Bool) (wx : w.length=x.length) (wz : w.length=z.length)
    (same : rel B w x z) :
    (convert B w gs).length=gs.length ∧ (∀g∈convert B w gs,Legal g) ∧
    rel B (endPrice B w gs) (endPrice B x gs)
      ((convert B w gs).foldl (fun u g=>u++[bit u g]) z) := by
  induction gs generalizing w x z with
  | nil=>simpa [convert,endPrice] using same
  | cons g t ih=>
    obtain ⟨lg,next⟩:=step positive same g (legal g (by simp))
    obtain ⟨len,all,last⟩:=ih (fun g h=>legal g (by simp [h]))
      (w++[price B w g]) (x++[price B x g]) (z++[bit z (pick B w g)])
      (by simp [wx]) (by simp [wz]) (append_rel wx wz same next)
    refine ⟨by simp [convert,len],?_,last⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact lg
    · exact all _ h

/-- A Boolean DAG of identical gate count selects the least formal parse price. -/
theorem physical {B : ℕ} (big : 1<B) (C : Circuit) (legal : Monotone2 C) (n : ℕ) :
    ∃D : Circuit,Monotone2 D ∧ D.size=C.size ∧ ∀x : Fin n→Bool,
      D.eval (List.ofFn x)=true ↔
        let top:=(endPrice B (List.replicate n 1) C.gates).getD C.output B
        top<B ∧ (endPrice B (List.ofFn (fun i=>if x i=true then 1 else B)) C.gates).getD C.output B=top := by
  let w:=List.replicate n 1
  let D : Circuit:=⟨convert B w C.gates,C.output⟩
  have old : ∀g∈C.gates,Legal g:=by
    intro g mem
    simpa [Legal,Set.mem_insert_iff,Set.mem_singleton_iff] using legal g mem
  have valid (x : Fin n→Bool) :=
    loop (B:=B) (by omega) C.gates old w (List.ofFn (fun i=>if x i=true then 1 else B)) (List.ofFn x)
      (by simp [w]) (by simp [w]) (by
        intro i
        by_cases h:i<n
        · cases hx:x ⟨i,h⟩ <;> simp [Good,w,List.getD_eq_getElem?_getD,h,hx] <;> omega
        · simp [Good,w,List.getD_eq_getElem?_getD,h])
  obtain ⟨length,validD,_⟩:=valid (fun _=>false)
  refine ⟨D,?_,length,?_⟩
  · intro g mem
    simpa [Legal,Set.mem_insert_iff,Set.mem_singleton_iff] using validD g mem
  · intro x
    exact ((valid x).2.2 C.output).2

end PEqualNP.Outside.L_meta_171437_aux.Tropical

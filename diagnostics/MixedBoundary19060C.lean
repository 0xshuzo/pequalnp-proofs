import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19060
open scoped BigOperators
abbrev Label := Finset (Fin 8)
def signature (p : Fin 16) : Label := Finset.univ.filter fun j : Fin 8 =>
  Nat.testBit p.val (j.val / 2) = decide (j.val % 2 = 1)
def codes : Finset Label := Finset.univ.image signature
theorem codes_card : codes.card=16 := by decide +kernel
theorem codes_width (p : Fin 16) : (signature p).card=4 := by
  have h : ∀ i : Fin 16, (signature i).card=4 := by decide +kernel
  exact h p
theorem capacity : ∀ a : Label, 2 ≤ a.card →
    (codes.filter (fun t => a⊆t)).card ≤ 4 := by decide +kernel

def Rich (a : Label) : Prop := 2≤a.card ∧ a.card<4
instance (a : Label) : Decidable (Rich a) := inferInstanceAs (Decidable (2≤a.card ∧ a.card<4))

def Generated (S : Finset Label) : Prop := ∀ t∈S, 2≤t.card →
  ∃ a∈S, ∃ b∈S, a⊂t ∧ b⊂t ∧ a∪b=t

theorem twoAuxiliaries (S : Finset Label) (hS : Generated S)
    (t : Label) (ht : t∈S) (cw : t.card=4) :
    ∃ a∈S, ∃ b∈S, a≠b ∧ Rich a ∧ Rich b ∧ a⊆t ∧ b⊆t := by
  obtain ⟨a,ha,b,hb,at',bt',eq⟩ := hS t ht (by omega)
  have ca := Finset.card_lt_card at'
  have cb := Finset.card_lt_card bt'
  have bound := Finset.card_union_le a b
  rw [eq] at bound
  have sub (x : Label) (mem : x∈S) (strict : x⊂t) (cx : x.card=3) :
      ∃ y∈S, x≠y ∧ Rich y ∧ y⊆t := by
    obtain ⟨u,hu,v,hv,ux,vx,union⟩ := hS x mem (by omega)
    have cu := Finset.card_lt_card ux
    have cv := Finset.card_lt_card vx
    have bound' := Finset.card_union_le u v
    rw [union] at bound'
    by_cases e : 2 ≤ u.card
    · exact ⟨u,hu,ne_of_gt (show x.card>u.card by omega) ∘ congrArg Finset.card,
        ⟨e,by omega⟩,ux.1.trans strict.1⟩
    · exact ⟨v,hv,ne_of_gt (show x.card>v.card by omega) ∘ congrArg Finset.card,
        ⟨by omega,by omega⟩,vx.1.trans strict.1⟩
  by_cases ea : 2≤a.card
  · by_cases eb : 2≤b.card
    · have ne : a≠b := by
        rintro rfl
        simp only [Finset.union_self] at eq
        exact at'.ne eq
      exact ⟨a,ha,b,hb,ne,⟨ea,by omega⟩,⟨eb,by omega⟩,at'.1,bt'.1⟩
    · obtain ⟨y,hy,ne,r,le⟩ := sub a ha at' (by omega)
      exact ⟨a,ha,y,hy,ne,⟨ea,by omega⟩,r,at'.1,le⟩
  · obtain ⟨y,hy,ne,r,le⟩ := sub b hb bt' (by omega)
    exact ⟨b,hb,y,hy,ne,⟨by omega,by omega⟩,r,bt'.1,le⟩

theorem generatedPrice (S : Finset Label) (hS : Generated S) (wanted : codes⊆S) :
    24 ≤ (S.filter fun t => 2≤t.card).card := by
  classical
  let aux := S.filter Rich
  have low (t : Label) (ht : t∈codes) : 2 ≤ (aux.filter fun a => a⊆t).card := by
    have width : t.card=4 := by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      exact codes_width p
    obtain ⟨a,ha,b,hb,ne,ra,rb,at',bt'⟩ := twoAuxiliaries S hS t (wanted ht) width
    exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,ra⟩,at'⟩,
      b,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,rb⟩,bt'⟩,ne⟩
  have doubleCount : (∑ t∈codes, (aux.filter fun a => a⊆t).card)
        = ∑ a∈aux, (codes.filter fun t => a⊆t).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have lhs := Finset.sum_le_sum low
  have rhs := Finset.sum_le_sum (s:=aux) (g:=fun _ => 4) (fun a ha =>
    capacity a (Finset.mem_filter.mp ha).2.1)
  rw [doubleCount] at lhs
  simp only [Finset.sum_const,smul_eq_mul,codes_card] at lhs rhs
  have many : 8 ≤ aux.card := by omega
  have dis : Disjoint codes aux := by
    refine Finset.disjoint_left.mpr ?_
    intro t hc ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
    have r := (Finset.mem_filter.mp ha).2
    exact (Nat.not_lt_of_ge (codes_width p).ge) r.2
  have inc : codes∪aux ⊆ S.filter fun t => 2≤t.card := by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · refine Finset.mem_filter.mpr ⟨wanted h,?_⟩
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      rw [codes_width]; decide
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
  have size := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis,codes_card] at size
  omega

open PEqualNP.CircuitLowerBounds
abbrev Bank := Nat → Bool
structure Ledger where
  active : Finset Nat
  tag : Nat → Label
  made : Finset Label
namespace Ledger
def valid (L : Ledger) : Prop := Generated L.made ∧ ∀ i∈L.active, L.tag i ∈ L.made
def cost (L : Ledger) := L.active.card+(L.made.filter fun a=>2≤a.card).card
def reads (L : Ledger) (x : Bank) (j : Fin 8) : Prop :=
  ∃ i∈L.active, x i = true ∧ j∈L.tag i

theorem insertUnion (S : Finset Label) (h : Generated S)
    (a b : Label) (ha : a∈S) (hb : b∈S) : Generated (insert (a∪b) S) := by
  intro t ht ht2
  by_cases old : t∈S
  · obtain ⟨u,hu,v,hv,ut,vt,eq⟩ := h t old ht2
    exact ⟨u,Finset.mem_insert_of_mem hu,v,Finset.mem_insert_of_mem hv,ut,vt,eq⟩
  · have eq := (Finset.mem_insert.mp ht).resolve_right old
    subst t
    have na : a ≠ a∪b := fun e => old (e ▸ ha)
    have nb : b ≠ a∪b := fun e => old (e ▸ hb)
    exact ⟨a,Finset.mem_insert_of_mem ha,b,Finset.mem_insert_of_mem hb,
      lt_of_le_of_ne Finset.subset_union_left na, lt_of_le_of_ne Finset.subset_union_right nb,rfl⟩

def give (L : Ledger) (i : Nat) (a : Label) : Ledger :=
  if i∈L.active then
    ⟨L.active,Function.update L.tag i (L.tag i ∪ a),insert (L.tag i ∪ a) L.made⟩
  else ⟨insert i L.active, Function.update L.tag i a,L.made⟩

theorem giveValid (L : Ledger) (h : L.valid) (i : Nat) (a : Label) (ha : a∈L.made) :
    (L.give i a).valid := by
  by_cases hi : i∈L.active
  · unfold give; rw [if_pos hi]
    refine ⟨insertUnion _ h.1 _ _ (h.2 i hi) ha,?_⟩
    intro k hk; by_cases eq : k=i
    · subst k; simp
    · change Function.update L.tag i (L.tag i ∪ a) k ∈ insert (L.tag i ∪ a) L.made
      rw [Function.update_of_ne eq]
      exact Finset.mem_insert_of_mem (h.2 k hk)
  · unfold give; rw [if_neg hi]
    refine ⟨h.1,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|mem
    · simpa using ha
    · have ne : k≠i := fun e=>hi (e ▸ mem)
      simpa [Function.update_of_ne ne] using h.2 k mem

theorem giveCost (L : Ledger) (i : Nat) (a : Label) :
    (L.give i a).cost ≤ L.cost+1 := by
  unfold give cost
  by_cases hi : i∈L.active
  · rw [if_pos hi]
    by_cases rich : 2≤(L.tag i ∪ a).card
    · simp only [Finset.filter_insert,if_pos rich]
      have h := Finset.card_insert_le (L.tag i∪a) (L.made.filter fun t=>2≤t.card)
      omega
    · simp [Finset.filter_insert,rich]
  · rw [if_neg hi]
    simp [Finset.card_insert_of_notMem hi]; omega

theorem giveMade (L : Ledger) (i : Nat) (a : Label) : L.made⊆(L.give i a).made := by
  unfold give; split <;> simp

theorem giveReads (L : Ledger) (i : Nat) (a : Label) (x : Bank) (j : Fin 8) :
    (L.give i a).reads x j ↔ L.reads x j ∨ x i=true ∧ j∈a := by
  unfold give reads; split_ifs with hi
  · constructor
    · rintro ⟨k,hk,hx,ht⟩
      by_cases eq : k=i
      · subst k; simp only [Function.update_self,Finset.mem_union] at ht
        rcases ht with old|extra
        · exact Or.inl ⟨i,hi,hx,old⟩
        · exact Or.inr ⟨hx,extra⟩
      · exact Or.inl ⟨k,hk,hx,by simpa [Function.update_of_ne eq] using ht⟩
    · rintro (⟨k,hk,hx,ht⟩|⟨hx,ht⟩)
      · refine ⟨k,hk,hx,?_⟩
        by_cases eq:k=i
        · subst k; simpa using (Finset.mem_union_left a ht)
        · simpa [Function.update_of_ne eq] using ht
      · exact ⟨i,hi,hx,by simpa using (Finset.mem_union_right (L.tag i) ht)⟩
  · constructor
    · rintro ⟨k,hk,hx,ht⟩
      rcases Finset.mem_insert.mp hk with rfl|ha
      · exact Or.inr ⟨hx,by simpa using ht⟩
      · have ne : k≠i := fun e=>hi (e ▸ ha)
        exact Or.inl ⟨k,ha,hx,by simpa [Function.update_of_ne ne] using ht⟩
    · rintro (⟨k,ha,hx,ht⟩|⟨hx,ht⟩)
      · have ne : k≠i := fun e=>hi (e ▸ ha)
        exact ⟨k,Finset.mem_insert_of_mem ha,hx,by simpa [Function.update_of_ne ne] using ht⟩
      · exact ⟨i,Finset.mem_insert_self _ _,hx,by simpa using ht⟩

def scatter (L : Ledger) (a : Label) : List Nat → Ledger
  | [] => L
  | i::is => (L.give i a).scatter a is

theorem scatterSpec (L : Ledger) (a : Label) (ha : a∈L.made) (hl : L.valid) (is : List Nat) :
    (L.scatter a is).valid ∧ (L.scatter a is).cost ≤ L.cost+is.length ∧
    ∀ x j, (L.scatter a is).reads x j ↔ L.reads x j ∨ j∈a ∧ ∃ i∈is,x i=true := by
  induction is generalizing L with
  | nil => exact ⟨hl,by simp [scatter],by simp [scatter]⟩
  | cons i is ih =>
    obtain ⟨valid,sz,eq⟩ := ih (L.give i a) (L.giveMade i a ha) (L.giveValid hl i a ha)
    refine ⟨valid,?_,?_⟩
    · have cost := L.giveCost i a
      simp only [scatter,List.length_cons];omega
    · intro x j
      rw [scatter,eq,L.giveReads]
      simp only [List.mem_cons]
      grind

def stepOR (n : Nat) (ins : List Nat) (x : Bank) : Bank :=
  fun i => if i=n then ins.any x else x i

theorem pull (L : Ledger) (hl : L.valid) (n : Nat) (ins : List Nat) (hf : ins.length≤2) :
    ∃ K : Ledger, K.valid ∧ K.cost≤L.cost+1 ∧ ∀ x j, K.reads x j ↔ L.reads (stepOR n ins x) j := by
  by_cases use : n∈L.active
  · let R : Ledger := ⟨L.active.erase n,L.tag,L.made⟩
    have hr : R.valid := ⟨hl.1,fun k hk=>hl.2 k (Finset.mem_erase.mp hk).2⟩
    obtain ⟨v,c,h⟩ := R.scatterSpec (L.tag n) (hl.2 n use) hr ins
    refine ⟨R.scatter (L.tag n) ins,v,?_,?_⟩
    · have card := Finset.card_erase_add_one use
      dsimp [cost,R] at c ⊢; omega
    · intro x j
      rw [h]
      change (∃ i∈L.active.erase n, x i=true ∧ j∈L.tag i) ∨ _ ↔ _
      simp only [reads,stepOR,Finset.mem_erase,List.any_eq_true]
      grind
  · refine ⟨L,hl,by omega,?_⟩
    intro x j
    unfold reads stepOR
    grind
end Ledger

namespace Ledger
def atoms : Finset Label := Finset.univ.image (fun j : Fin 8=>({j}:Label))
def emptyLedger : Ledger := ⟨∅,fun _=>∅,atoms⟩
def startLedger (w : Fin 8→Nat) : List (Fin 8) → Ledger
  | [] => emptyLedger
  | j::js => (startLedger w js).give (w j) {j}

theorem startSpec (w : Fin 8→Nat) (js : List (Fin 8)) :
    (startLedger w js).valid ∧ (startLedger w js).cost≤js.length ∧
    atoms⊆(startLedger w js).made ∧ ∀ x j, (startLedger w js).reads x j ↔ j∈js ∧ x (w j)=true := by
  induction js with
  | nil =>
    have atomCard (a : Label) (ha : a∈atoms) : a.card=1 := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.card_singleton _
    have no : (atoms.filter (fun a=>2≤a.card))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨m,c⟩ := Finset.mem_filter.mp ha
      have := atomCard a m
      omega
    refine ⟨⟨?_,by simp [startLedger,emptyLedger]⟩,?_,by simp [startLedger,emptyLedger],?_⟩
    · intro a ha h
      have := atomCard _ ha; omega
    · simp [startLedger,emptyLedger,cost,no]
    · simp [startLedger,emptyLedger,reads]
  | cons j js ih =>
    let K := startLedger w js
    obtain ⟨v,c,m,r⟩ := ih
    have single : ({j}:Label)∈K.made := m (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    refine ⟨K.giveValid v _ _ single,?_,m.trans (K.giveMade _ _),?_⟩
    · have := K.giveCost (w j) {j}
      change (K.give (w j) {j}).cost ≤ js.length+1
      change K.cost ≤ js.length at c
      omega
    · intro x i
      rw [startLedger,giveReads,r]
      simp only [Finset.mem_singleton,List.mem_cons]
      grind

end Ledger
def gateValue (g : Gate) (x : Bank) : Bool := g.op.eval (g.inputs.map x)

def step (n : Nat) (g : Gate) (x : Bank) : Bank :=
  fun j => if j = n then gateValue g x else x j

def execute : (n : Nat) → List Gate → Bank → Bank
  | _, [], x => x
  | n, g :: gs, x => execute (n+1) gs (step n g x)


def pullList (l : List Bool) : Bank := fun i => l.getD i false

def listGate (l : List Bool) (g : Gate) : List Bool :=
  l ++ [gateValue g (pullList l)]

theorem pullStep (l : List Bool) (g : Gate) :
    pullList (listGate l g) = step l.length g (pullList l) := by
  funext i
  by_cases eq : i = l.length
  · subst i
    simp [pullList, listGate, step, List.getD_eq_getElem?_getD]
  · by_cases lt : i < l.length
    · simpa only [pullList, listGate, step, if_neg eq] using
        List.getD_append l [gateValue g (pullList l)] false i lt
    · have hlo : l.length ≤ i := by omega
      have hhi : (listGate l g).length ≤ i := by simp [listGate]; omega
      simp only [pullList, step, if_neg eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlo, List.getElem?_eq_none hhi, Option.getD_none]

theorem pullExecute (gs : List Gate) (l : List Bool) :
    pullList (gs.foldl listGate l) = execute l.length gs (pullList l) := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih, execute, pullStep]
    simp [listGate]

def probes (p : Fin 16) := List.ofFn (fun q : Fin 16 => decide (q = p))

def zeroBank : Bank := fun _ => false

theorem getOfFn {n : Nat} (x : Fin n → Bool) (i : Nat) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]


theorem probe_read (p : Fin 16) (i : Nat) : pullList (probes p) i=true ↔ i=p.val := by
  by_cases lo : i<16
  · unfold pullList probes
    rw [getOfFn _ i lo]
    simp [Fin.ext_iff]
  · have beyond : (probes p).length ≤ i := by simp [probes];omega
    have ne : i≠p.val := fun e => lo (e ▸ p.isLt)
    simp [pullList,List.getD_eq_getElem?_getD,List.getElem?_eq_none beyond,ne]

theorem reverseAll (K : Ledger) (v : K.valid) (n : Nat) (gs : List Gate)
    (ok : ∀ g∈gs,g.op=.or ∧ g.inputs.length≤2) :
    ∃ L : Ledger,L.valid ∧ L.cost≤K.cost+gs.length ∧
    ∀ x j,L.reads x j ↔ K.reads (execute n gs x) j := by
  induction gs generalizing n with
  | nil => exact ⟨K,v,by simp,by simp [execute]⟩
  | cons g gs ih =>
    obtain ⟨A,ha,ca,ra⟩ := ih (n+1) (fun h hh=>ok h (List.mem_cons_of_mem _ hh))
    obtain ⟨op,fan⟩ := ok g List.mem_cons_self
    obtain ⟨L,hl,cl,rl⟩ := A.pull ha n g.inputs fan
    refine ⟨L,hl,by simp only [List.length_cons];omega,?_⟩
    intro x j
    have eq : Ledger.stepOR n g.inputs x=step n g x := by
      funext i
      simp [Ledger.stepOR,step,gateValue,op,GateOp.eval,List.any_map,Function.comp_def]
    rw [rl,eq,ra,execute]

theorem physicalOrLower (C : Circuit) (ok : ∀ g∈C.gates, g.op=.or ∧ g.inputs.length≤2)
    (w : Fin 8→Nat)
    (obs : ∀ j p, (C.wires (probes p)).getD (w j) false = true ↔ j∈signature p) :
    32 ≤ C.size := by
  classical
  let js := List.ofFn (fun j : Fin 8=>j)
  have all : ∀ j : Fin 8, j∈js := by
    change ∀ j : Fin 8, j ∈ List.ofFn (fun j : Fin 8=>j)
    decide +kernel
  have lng : js.length=8 := by simp [js]
  obtain ⟨v,c,_,reads⟩ := Ledger.startSpec w js
  obtain ⟨L,hL,cost,eq⟩ := reverseAll _ v 16 C.gates ok
  have ledger (p : Fin 16) (j : Fin 8) : p.val∈L.active ∧ j∈L.tag p.val ↔ j∈signature p := by
    have bank := eq (pullList (probes p)) j
    rw [reads] at bank
    have real := pullExecute C.gates (probes p)
    have len : (probes p).length=16 := by simp [probes]
    rw [len] at real
    rw [←real] at bank
    change L.reads (pullList (probes p)) j ↔ j∈js ∧ (C.wires (probes p)).getD (w j) false = true at bank
    simp only [Ledger.reads,probe_read,all, true_and,obs] at bank
    constructor
    · intro h; exact bank.mp ⟨p.val,h.1,rfl,h.2⟩
    · intro h; obtain ⟨i,hi,rfl,hj⟩ := bank.mpr h; exact ⟨hi,hj⟩
  have active (p : Fin 16) : p.val∈L.active := by
    have cw := codes_width p
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(signature p).card by omega)
    exact ((ledger p j).mpr hj).1
  have tags (p : Fin 16) : L.tag p.val=signature p := by
    ext j
    simpa only [active p,true_and] using ledger p j
  have ac : 16≤L.active.card := by
    have sub : Finset.range 16⊆L.active := fun p hp=>active ⟨p,Finset.mem_range.mp hp⟩
    simpa using Finset.card_le_card sub
  have wanted : codes ⊆ L.made := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    rw [←tags]; exact hL.2 _ (active p)
  have lb := generatedPrice _ hL.1 wanted
  change L.active.card+(L.made.filter fun t=>2≤t.card).card≤_ at cost
  change 32≤C.gates.length
  omega
def GoodStep (B : Fin 16 → Bank) (g : Gate) : Prop  := (∀ p, gateValue g (B p)=true) ∨
  ∃ is : List Nat, is.length ≤ 2 ∧ ∀ p, gateValue g (B p) = gateValue ⟨.or,is⟩ (B p)

def Rewritable (n : Nat) (B : Fin 16→Bank) : List Gate → Prop
  | [] => True
  | g::gs => GoodStep B g ∧ Rewritable (n+1) (fun p => step n g (B p)) gs

theorem substituteGate (n : Nat) (B D : Fin 16→Bank) (flag : Nat→Bool)
    (h : ∀ p i,B p i = (flag i || D p i)) (g : Gate) (hg : g.inputs.length≤2)
    (fresh : GoodStep B g) :
    ∃ (b : Gate) (top : Bool), b.op=.or ∧ b.inputs.length≤2 ∧
      ∀ p, gateValue g (B p) = (top || gateValue b (D p)) := by
  let empty : Gate := ⟨.or,[]⟩
  rcases fresh with always|⟨is,size,calcEq⟩
  · exact ⟨empty,true,rfl,by decide,fun p=>by simp [always p]⟩
  · by_cases anyTop : ∃ i∈is,flag i=true
    · refine ⟨empty,true,rfl,by decide,?_⟩
      intro p
      obtain ⟨i,hi,hit⟩ := anyTop
      rw [calcEq, Bool.true_or]
      change (is.map (B p)).any id = true
      apply List.any_eq_true.mpr
      refine ⟨B p i,List.mem_map.mpr ⟨i,hi,rfl⟩,?_⟩
      simp [h,hit]
    · refine ⟨⟨.or,is⟩,false,rfl,size,?_⟩
      intro p
      have same : is.map (B p)=is.map (D p) := by
        apply List.map_congr_left
        intro i hi
        have f : flag i=false := by cases z:flag i <;> simp_all
        simp [h,f]
      rw [calcEq, Bool.false_or]
      change GateOp.or.eval (is.map (B p)) = GateOp.or.eval (is.map (D p))
      rw [same]

theorem substituteList (n : Nat) (gs : List Gate) (B D : Fin 16→Bank) (flag : Nat→Bool)
    (h : ∀ p i,B p i = (flag i || D p i))
    (hg : ∀ g∈gs,g.inputs.length≤2) (hw : Rewritable n B gs) :
    ∃ (out : List Gate) (F : Nat→Bool), out.length=gs.length ∧
      (∀ g∈out,g.op=.or ∧ g.inputs.length≤2) ∧
      ∀ p i,execute n gs (B p) i = (F i || execute n out (D p) i) := by
  induction gs generalizing n B D flag with
  | nil => exact ⟨[],flag,rfl,by simp,by simpa [execute] using h⟩
  | cons g gs ih =>
    obtain ⟨b,f,op,fan,e⟩ := substituteGate n B D flag h g (hg _ List.mem_cons_self) hw.1
    let F : Nat → Bool := Function.update flag n f
    have stepEq (p : Fin 16) (i : Nat) : step n g (B p) i = (F i || step n b (D p) i) := by
      by_cases atN:i=n
      · subst i;simpa [F,step] using e p
      · simpa [F,step,atN,Function.update_of_ne atN] using h p i
    obtain ⟨L,x,len,mon,res⟩ := ih (n+1) (fun p=>step n g (B p)) (fun p=>step n b (D p))
      F stepEq (fun t ht=>hg t (List.mem_cons_of_mem _ ht)) hw.2
    refine ⟨b::L,x,by simp [len],?_,?_⟩
    · intro a ha; rcases List.mem_cons.mp ha with rfl|mem
      · exact ⟨op,fan⟩
      · exact mon _ mem
    · exact res

theorem mixedObstruction (C : Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (w : Fin 8→Nat) (obs : ∀ j p, (C.wires (probes p)).getD (w j) false = true ↔ j∈signature p)
    (cost : C.size≤31) : ¬Rewritable 16 (fun p=>pullList (probes p)) C.gates := by
  intro hw
  let B (p : Fin 16) := pullList (probes p)
  obtain ⟨out,F,len,mono',sim⟩ := substituteList 16 C.gates B B (fun _=>false)
    (by simp) (fun g hg=>(mono g hg).2) hw
  let D : Circuit := ⟨out,0⟩
  have execEq (C' : Circuit) (p : Fin 16) : pullList (C'.wires (probes p)) = execute 16 C'.gates (B p) := by
    have z := pullExecute C'.gates (probes p)
    have length : (probes p).length=16 := by simp [probes]
    rw [length] at z;exact z
  have waves (p : Fin 16) (i : Nat) : (C.wires (probes p)).getD i false = (F i || (D.wires (probes p)).getD i false) := by
    change pullList (C.wires (probes p)) i = (F i || pullList (D.wires (probes p)) i)
    rw [execEq,execEq];exact sim p i
  have eachMissing : ∀ j:Fin 8,∃ p:Fin 16,j∉signature p := by decide +kernel
  have notTop (j : Fin 8) : F (w j)=false := by
    obtain ⟨p,hp⟩ := eachMissing j
    cases eq : F (w j) with
    | false => rfl
    | true =>
      exfalso;apply hp;apply (obs j p).mp
      rw [waves,eq,Bool.true_or]
  have lb := physicalOrLower D mono' w (fun j p=>by
    simpa only [waves p (w j),notTop,Bool.false_or] using obs j p)
  change 32≤out.length at lb
  change C.gates.length≤31 at cost
  omega

end PEqualNP.Outside.L_meta_19060

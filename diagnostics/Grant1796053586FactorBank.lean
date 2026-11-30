import PEqualNP.Defs

namespace PEqualNP.Outside.Grant1796053586FactorBank
open scoped BigOperators
abbrev Label := Finset (Fin 10)
def signature (p : Fin 16) : Label := Finset.univ.filter fun j : Fin 10 =>
  (![520,68,36,272,132,592,9,162,592,132,520,68,10,36,272,161] p : Nat).testBit j.val
def codes : Finset Label := Finset.univ.image signature
theorem codes_card : codes.card=10 := by decide +kernel
theorem codes_width (p : Fin 16) : 2 ≤ (signature p).card := by
  have h : ∀ i : Fin 16, 2 ≤ (signature i).card := by decide +kernel
  exact h p

def Generated (S : Finset Label) : Prop := ∀ t∈S, 2≤t.card →
  ∃ a∈S, ∃ b∈S, a⊂t ∧ b⊂t ∧ a∪b=t

theorem need_pair {S : Finset Label} (gen : Generated S) {t : Label} (mem : t ∈ S)
    (three : t.card = 3) : ∃ a ∈ S, a ⊂ t ∧ a.card = 2 := by
  obtain ⟨a,ha,b,hb,at',bt',eq⟩ := gen t mem (by omega)
  have ca := Finset.card_lt_card at'
  have cb := Finset.card_lt_card bt'
  have u := Finset.card_union_le a b
  rw [eq] at u
  by_cases h : a.card=2
  · exact ⟨a,ha,at',h⟩
  · exact ⟨b,hb,bt',by omega⟩

theorem generatedPrice (S : Finset Label) (gen : Generated S) (wanted : codes ⊆ S) :
    12 ≤ (S.filter fun t=>2≤t.card).card := by
  classical
  have mem (i : Fin 16) : signature i ∈ codes := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨a,ha,hta,ca⟩ := need_pair gen (wanted (mem 5)) (by decide +kernel)
  obtain ⟨b,hb,htb,cb⟩ := need_pair gen (wanted (mem 7)) (by decide +kernel)
  have absent : ∀ (i : Fin 16) (z : Label), i=5 ∨ i=7 → z.card=2 → z⊂signature i → z∉codes := by
    intro i z hi
    rcases hi with rfl|rfl
    · exact (by decide +kernel : ∀ z : Label, z.card=2 → z⊂signature 5 → z∉codes) z
    · exact (by decide +kernel : ∀ z : Label, z.card=2 → z⊂signature 7 → z∉codes) z
  have ab : a ≠ b := by
    rintro rfl
    have empty : Disjoint (signature 5) (signature 7) := by decide +kernel
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<a.card by omega)
    exact Finset.disjoint_left.mp empty (hta.le hi) (htb.le hi)
  have na := absent 5 a (Or.inl rfl) ca hta
  have nb := absent 7 b (Or.inr rfl) cb htb
  have sub : insert a (insert b codes) ⊆ S.filter fun t=>2≤t.card := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_filter.mpr ⟨ha,by omega⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_filter.mpr ⟨hb,by omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨wanted hz,?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact codes_width i
  have bound := Finset.card_le_card sub
  have ax : a∉insert b codes := by simpa [ab] using na
  rw [Finset.card_insert_of_notMem ax,Finset.card_insert_of_notMem nb,codes_card] at bound
  exact bound

open PEqualNP.CircuitLowerBounds
abbrev Bank := Nat → Bool
structure Ledger where
  active : Finset Nat
  tag : Nat → Label
  made : Finset Label
namespace Ledger
def valid (L : Ledger) : Prop := Generated L.made ∧ ∀ i∈L.active, L.tag i ∈ L.made
def cost (L : Ledger) := L.active.card+(L.made.filter fun a=>2≤a.card).card
def reads (L : Ledger) (x : Bank) (j : Fin 10) : Prop :=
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

theorem giveReads (L : Ledger) (i : Nat) (a : Label) (x : Bank) (j : Fin 10) :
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
def atoms : Finset Label := Finset.univ.image (fun j : Fin 10=>({j}:Label))
def emptyLedger : Ledger := ⟨∅,fun _=>∅,atoms⟩
def startLedger (w : Fin 10→Nat) : List (Fin 10) → Ledger
  | [] => emptyLedger
  | j::js => (startLedger w js).give (w j) {j}

theorem startSpec (w : Fin 10→Nat) (js : List (Fin 10)) :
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
    (w : Fin 10→Nat)
    (obs : ∀ j p, (C.wires (probes p)).getD (w j) false = true ↔ j∈signature p) :
    18 ≤ C.size := by
  classical
  let js := List.ofFn (fun j : Fin 10=>j)
  have all : ∀ j : Fin 10, j∈js := by
    change ∀ j : Fin 10, j ∈ List.ofFn (fun j : Fin 10=>j)
    decide +kernel
  have lng : js.length=10 := by simp [js]
  obtain ⟨v,c,_,reads⟩ := Ledger.startSpec w js
  obtain ⟨L,hL,cost,eq⟩ := reverseAll _ v 16 C.gates ok
  have ledger (p : Fin 16) (j : Fin 10) : p.val∈L.active ∧ j∈L.tag p.val ↔ j∈signature p := by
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
  change 18≤C.gates.length
  omega
end PEqualNP.Outside.Grant1796053586FactorBank

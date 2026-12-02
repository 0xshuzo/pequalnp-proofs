import PEqualNP.Defs

namespace PEqualNP.Outside.RankGlue25014
abbrev W := BitVec 8
abbrev N := BitVec 5
abbrev Label := Finset (Fin 8)
def heavy (x : W) : Bool := x &&& (x-1) != 0
def bits (x : W) : Label := Finset.univ.filter fun j : Fin 8 => x.getLsbD j.val
def undo (s : Label) : W := (List.finRange 8).foldl
  (fun z j => if j ∈ s then z ||| ((1 : W) <<< j.val) else z) 0
theorem undoBits : ∀ x : W, undo (bits x) = x := by decide +kernel
theorem bitsInj : Function.Injective bits := by
  intro x y eq
  rw [←undoBits x,←undoBits y,eq]
theorem weight : ∀ x : W, heavy x = true ↔ 2 ≤ (bits x).card := by decide +kernel
theorem positive : ∀ x : W, x≠0 → 0 < (bits x).card := by decide +kernel

def support (xs : List W) := xs.toFinset.filter fun x => heavy x = true
def fresh (x : W) (s : List W) : Bool := heavy x && !(s.contains x)
def countN : List W → List W → Nat
  | [], _ => 0
  | x::l,s => (if fresh x s then 1 else 0) + countN l (x::s)
def countB : List W → List W → N
  | [], _ => 0
  | x::l,s => (if fresh x s then 1 else 0) + countB l (x::s)

theorem countCast (l s : List W) : countB l s = BitVec.ofNat 5 (countN l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    cases h : fresh x s <;> simp [countB,countN,h,ih,BitVec.ofNat_add]

theorem supportCons (x : W) (s : List W) :
    (support (x::s)).card = (if fresh x s then 1 else 0) + (support s).card := by
  by_cases hm : x ∈ s
  · have h : x ∈ s.toFinset := by simpa using hm
    simp [support,fresh,hm,Finset.insert_eq_of_mem h]
  · cases hx : heavy x with
    | false => simp [support,fresh,hx,Finset.filter_insert]
    | true =>
      have no : x ∉ support s := by simp [support,hm]
      simp [support,fresh,hm,hx,Finset.filter_insert,Nat.add_comm]

theorem total (xs s : List W) :
    countN xs s + (support s).card = (support (xs.reverse ++ s)).card := by
  induction xs generalizing s with
  | nil => simp [countN]
  | cons x xs ih =>
    have h := ih (x::s)
    rw [supportCons] at h
    simpa [countN,List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem supportBound (xs : List W) (hl : xs.length ≤ 16) (h : (13:N) ≤ countB xs []) :
    13 ≤ (support xs).card := by
  have hc := total xs []
  have he : (support xs.reverse) = support xs := by simp [support]
  simp [support] at hc
  have same : countN xs [] = (support xs).card := by simpa [support] using hc
  have bounded : (support xs).card ≤ xs.length :=
    (Finset.card_filter_le ..).trans (List.toFinset_card_le xs)
  rw [countCast,same] at h
  change 13 ≤ (support xs).card % 32 at h
  omega

def codes (v : Fin 16 → W) : Finset Label := Finset.univ.image fun p => bits (v p)
theorem codesBound (v : Fin 16 → W) (h : (13 : N) ≤ countB (List.ofFn v) []) :
    13 ≤ ((codes v).filter fun t => 2 ≤ t.card).card := by
  let fs := support (List.ofFn v)
  have sub : fs.image bits ⊆ (codes v).filter fun t => 2 ≤ t.card := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_filter.mp hu with ⟨old,good⟩
    have uh : u ∈ List.ofFn v := by simpa using old
    obtain ⟨p,hp⟩ := List.mem_ofFn.mp uh
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,congrArg bits hp⟩,(weight u).mp good⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ bitsInj] at le
  exact (supportBound _ (by simp) h).trans le
def Generated (S : Finset Label) : Prop := ∀ t∈S, 2≤t.card →
  ∃ a∈S, ∃ b∈S, a⊂t ∧ b⊂t ∧ a∪b=t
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

theorem generalPhysical (v : Fin 16 → W)
    (hv : ∀ p, v p ≠ 0) (hr : (13 : N) ≤ countB (List.ofFn v) []) (C : Circuit) (ok : ∀ g∈C.gates, g.op=.or ∧ g.inputs.length≤2)
    (w : Fin 8→Nat)
    (obs : ∀ j p, (C.wires (probes p)).getD (w j) false = true ↔ j∈bits (v p)) :
    21 ≤ C.size := by
  classical
  let js := List.ofFn (fun j : Fin 8=>j)
  have all : ∀ j : Fin 8, j∈js := by
    change ∀ j : Fin 8, j ∈ List.ofFn (fun j : Fin 8=>j)
    decide +kernel
  have lng : js.length=8 := by simp [js]
  obtain ⟨v,c,_,reads⟩ := Ledger.startSpec w js
  obtain ⟨L,hL,cost,eq⟩ := reverseAll _ v 16 C.gates ok
  have ledger (p : Fin 16) (j : Fin 8) : p.val∈L.active ∧ j∈L.tag p.val ↔ j∈bits (v p) := by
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
    have cw := positive (v p) (hv p)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(bits (v p)).card by omega)
    exact ((ledger p j).mpr hj).1
  have tags (p : Fin 16) : L.tag p.val=bits (v p) := by
    ext j
    simpa only [active p,true_and] using ledger p j
  have ac : 16≤L.active.card := by
    have sub : Finset.range 16⊆L.active := fun p hp=>active ⟨p,Finset.mem_range.mp hp⟩
    simpa using Finset.card_le_card sub
  have wanted : codes v ⊆ L.made := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    rw [←tags]; exact hL.2 _ (active p)
  have sub : (codes v).filter (fun t=>2≤t.card) ⊆ L.made.filter (fun t=>2≤t.card) := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨wanted (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
  have lb := (codesBound v hr).trans (Finset.card_le_card sub)
  change L.active.card+(L.made.filter fun t=>2≤t.card).card≤_ at cost
  change 21≤C.gates.length
  omega
end PEqualNP.Outside.RankGlue25014

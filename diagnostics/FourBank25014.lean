import PEqualNP.Defs

set_option maxRecDepth 8000

namespace PEqualNP.Outside.FourBank25014
open scoped BigOperators
abbrev Label := Finset (Fin 8)
def word (k : Fin 64) (p : Fin 16) : Nat := 
  match k.val with
  | 0 => ![72,17,130,20,136,80,40,26,73,146,74,20,82,152,129,42] p
  | 1 => ![72,1,130,4,136,80,40,26,73,146,74,20,82,152,161,42] p
  | 2 => ![72,1,130,20,136,80,40,26,73,146,74,20,82,152,129,42] p
  | 3 => ![72,17,130,4,136,80,40,26,73,146,74,20,82,152,129,42] p
  | 4 => ![72,1,130,4,136,80,40,26,73,146,74,20,82,152,129,42] p
  | 5 => ![72,17,130,20,136,80,40,26,73,146,74,4,82,152,129,42] p
  | 6 => ![72,1,130,4,136,80,40,26,73,146,74,4,82,152,161,42] p
  | 7 => ![72,1,130,20,136,80,40,26,73,146,74,4,82,152,129,42] p
  | 8 => ![72,17,130,4,136,80,40,26,73,146,74,4,82,152,129,42] p
  | 9 => ![72,1,130,4,136,80,40,26,73,146,74,4,82,152,129,42] p
  | 10 => ![72,1,130,4,160,80,96,26,73,130,74,20,82,136,37,42] p
  | 11 => ![34,16,129,4,136,66,10,97,74,33,104,20,100,9,146,168] p
  | 12 => ![72,17,130,20,136,80,32,26,73,146,74,20,82,152,129,42] p
  | 13 => ![72,1,130,4,136,80,32,26,73,146,74,20,82,152,161,42] p
  | 14 => ![72,1,130,20,136,80,32,26,73,146,74,20,82,152,129,42] p
  | 15 => ![72,17,130,4,136,80,32,26,73,146,74,20,82,152,129,42] p
  | 16 => ![72,1,130,4,136,80,32,26,73,146,74,20,82,152,129,42] p
  | 17 => ![72,18,129,20,136,80,40,25,74,145,73,20,81,152,130,40] p
  | 18 => ![72,18,129,20,136,80,32,25,74,145,73,20,81,152,130,40] p
  | 19 => ![72,18,129,20,136,80,40,25,74,145,73,4,81,152,130,40] p
  | 20 => ![72,18,129,4,136,80,40,25,74,145,73,20,81,152,130,40] p
  | 21 => ![72,18,129,4,136,80,32,25,74,145,73,20,81,152,130,40] p
  | 22 => ![72,18,129,4,136,80,40,25,74,145,73,4,81,152,130,40] p
  | 23 => ![72,17,130,20,136,80,40,26,73,146,74,20,82,152,129,34] p
  | 24 => ![72,17,130,20,136,80,40,26,73,146,74,4,82,152,129,34] p
  | 25 => ![72,17,130,20,136,80,32,26,73,146,74,20,82,152,129,34] p
  | 26 => ![72,18,129,20,136,80,40,25,74,145,73,20,81,152,130,32] p
  | 27 => ![72,18,129,20,136,80,32,25,74,145,73,20,81,152,130,32] p
  | 28 => ![72,18,129,20,136,80,40,25,74,145,73,4,81,152,130,32] p
  | 29 => ![72,1,130,20,136,80,40,26,73,146,74,20,82,152,129,34] p
  | 30 => ![72,1,130,20,136,80,40,26,73,146,74,4,82,152,129,34] p
  | 31 => ![72,1,130,20,136,80,32,26,73,146,74,20,82,152,129,34] p
  | 32 => ![74,33,162,132,168,70,104,26,96,130,66,36,18,136,33,42] p
  | 33 => ![74,33,162,148,168,70,104,26,96,130,66,4,18,136,1,42] p
  | 34 => ![74,33,162,132,168,70,104,26,96,130,66,4,18,136,33,42] p
  | 35 => ![74,33,162,132,168,70,104,26,96,130,66,36,18,136,1,42] p
  | 36 => ![74,33,162,132,168,70,104,26,96,130,66,4,18,136,1,42] p
  | 37 => ![74,1,162,132,168,70,104,26,96,130,66,36,18,136,33,42] p
  | 38 => ![74,1,162,148,168,70,104,26,96,130,66,4,18,136,1,42] p
  | 39 => ![74,1,162,132,168,70,104,26,96,130,66,4,18,136,33,42] p
  | 40 => ![74,1,162,132,168,70,104,26,96,130,66,36,18,136,1,42] p
  | 41 => ![74,1,162,132,168,70,104,26,96,130,66,4,18,136,1,42] p
  | 42 => ![74,33,162,132,168,70,104,18,96,130,66,36,18,136,33,42] p
  | 43 => ![74,1,162,132,168,70,104,18,96,130,66,36,18,136,33,42] p
  | 44 => ![74,33,162,132,168,70,104,18,96,130,66,36,18,136,1,42] p
  | 45 => ![74,1,162,132,168,70,104,18,96,130,66,36,18,136,1,42] p
  | 46 => ![161,18,9,84,40,133,162,97,132,65,36,16,5,72,2,168] p
  | 47 => ![74,33,130,21,136,70,104,26,96,144,66,4,80,136,1,42] p
  | 48 => ![74,33,162,132,168,70,104,26,96,130,66,36,16,136,33,42] p
  | 49 => ![74,33,162,148,168,70,104,26,96,130,66,4,16,136,1,42] p
  | 50 => ![74,33,162,132,168,70,104,26,96,130,66,4,16,136,33,42] p
  | 51 => ![74,33,162,132,168,70,104,26,96,130,66,36,16,136,1,42] p
  | 52 => ![74,33,162,132,168,70,104,26,96,130,66,4,16,136,1,42] p
  | 53 => ![74,33,162,132,168,70,104,18,96,130,66,36,16,136,33,42] p
  | 54 => ![74,33,162,132,168,70,104,18,96,130,66,36,16,136,1,42] p
  | 55 => ![74,33,162,132,168,70,104,24,96,130,66,36,18,136,33,42] p
  | 56 => ![74,33,162,132,168,70,104,16,96,130,66,36,18,136,33,42] p
  | 57 => ![74,1,162,132,168,70,104,24,96,130,66,36,18,136,33,42] p
  | 58 => ![74,1,162,132,168,70,104,16,96,130,66,36,18,136,33,42] p
  | 59 => ![74,33,162,132,168,70,104,24,96,130,66,36,16,136,33,42] p
  | 60 => ![74,33,162,132,168,70,104,16,96,130,66,36,16,136,33,42] p
  | 61 => ![74,33,162,132,168,70,104,24,96,130,66,4,18,136,33,42] p
  | 62 => ![74,1,162,132,168,70,104,24,96,130,66,4,18,136,33,42] p
  | _ => ![74,33,162,132,168,70,104,24,96,130,66,4,16,136,33,42] p
def signature (k : Fin 64) (p : Fin 16) : Label := Finset.univ.filter fun j : Fin 8 =>
  (word k p).testBit j.val
def codes (k : Fin 64) : Finset Label := Finset.univ.image (signature k)
theorem codes_width (k : Fin 64) (p : Fin 16) : 0 < (signature k p).card := by
  have all : ∀ (k : Fin 64) (p : Fin 16), 0 < (signature k p).card := by decide +kernel
  exact all k p
theorem codes_rich (k : Fin 64) : 13 ≤ ((codes k).filter fun t => 2 ≤ t.card).card := by
  have all : ∀ k : Fin 64, 13 ≤ ((codes k).filter fun t => 2 ≤ t.card).card := by decide +kernel
  exact all k

def allowed (k : Fin 64) : Finset Label :=
  insert ∅ (codes k ∪ (Finset.univ.image fun j : Fin 8 => ({j} : Label)))
def chosen (k : Fin 64) : Fin 16 := ![7,7,7,7,7,7,7,7,7,7,7,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,15,3,15,15,15,15,3,15,15,15,15,15,15,15,0,3,7,3,7,7,7,15,15,15,15,15,15,15,15,15,15,15] k

theorem exposedSmall (k : Fin 64) :
    3 ≤ (signature k (chosen k)).card ∧
    ∀ p : Fin 16, signature k p ⊂ signature k (chosen k) → (signature k p).card ≤ 1 := by
  have check : ∀ k : Fin 64, 3 ≤ (signature k (chosen k)).card ∧
      ∀ p : Fin 16, signature k p ⊂ signature k (chosen k) → (signature k p).card ≤ 1 := by decide +kernel
  exact check k

theorem loose (k : Fin 64) (a : Label) (ha : a ∈ allowed k)
    (sub : a ⊂ signature k (chosen k)) : a.card ≤ 1 := by
  rcases Finset.mem_insert.mp ha with h|h
  · subst a
    simp
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact (exposedSmall k).2 p sub
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      simp

theorem exposed (k : Fin 64) :
    2 ≤ (signature k (chosen k)).card ∧
    ∀ a ∈ allowed k, ∀ b ∈ allowed k, a ⊂ signature k (chosen k) →
      b ⊂ signature k (chosen k) → a ∪ b ≠ signature k (chosen k) := by
  have large := (exposedSmall k).1
  refine ⟨by omega, ?_⟩
  intro a ha b hb sa sb hu
  have h₁ := loose k a ha sa
  have h₂ := loose k b hb sb
  have h₃ := Finset.card_union_le a b
  rw [hu] at h₃
  omega

def Generated (S : Finset Label) : Prop := ∀ t∈S, 2≤t.card →
  ∃ a∈S, ∃ b∈S, a⊂t ∧ b⊂t ∧ a∪b=t
theorem generatedPrice (k : Fin 64) (S : Finset Label) (gen : Generated S)
    (wanted : codes k ⊆ S) : 14 ≤ (S.filter fun t=>2≤t.card).card := by
  classical
  have obs : signature k (chosen k) ∈ codes k := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  obtain ⟨a,ha,b,hb,ta,tb,u⟩ := gen _ (wanted obs) (exposed k).1
  have both : ∃ z ∈ S, z ∉ allowed k := by
    by_cases am : a ∈ allowed k
    · exact ⟨b,hb,fun bm => (exposed k).2 a am b bm ta tb u⟩
    · exact ⟨a,ha,am⟩
  obtain ⟨z,hz,miss⟩ := both
  have rich : 2 ≤ z.card := by
    by_contra! short
    by_cases h : z=∅
    · exact miss (by simp [allowed,h])
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (show z.card=1 by omega)
    exact miss (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)))
  have off : z ∉ ((codes k).filter fun t => 2 ≤ t.card) := by
    intro h
    exact miss (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp h).1))
  have sub : insert z ((codes k).filter fun t => 2 ≤ t.card) ⊆ S.filter fun t => 2 ≤ t.card := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_filter.mpr ⟨hz,rich⟩
    · exact Finset.mem_filter.mpr ⟨wanted (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem off] at bound
  have := codes_rich k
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

theorem physicalOrLower (k : Fin 64) (C : Circuit) (ok : ∀ g∈C.gates, g.op=.or ∧ g.inputs.length≤2)
    (w : Fin 8→Nat)
    (obs : ∀ j p, (C.wires (probes p)).getD (w j) false = true ↔ j∈signature k p) :
    22 ≤ C.size := by
  classical
  let js := List.ofFn (fun j : Fin 8=>j)
  have all : ∀ j : Fin 8, j∈js := by
    change ∀ j : Fin 8, j ∈ List.ofFn (fun j : Fin 8=>j)
    decide +kernel
  have lng : js.length=8 := by simp [js]
  obtain ⟨v,c,_,reads⟩ := Ledger.startSpec w js
  obtain ⟨L,hL,cost,eq⟩ := reverseAll _ v 16 C.gates ok
  have ledger (p : Fin 16) (j : Fin 8) : p.val∈L.active ∧ j∈L.tag p.val ↔ j∈signature k p := by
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
    have cw := codes_width k p
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(signature k p).card by omega)
    exact ((ledger p j).mpr hj).1
  have tags (p : Fin 16) : L.tag p.val=signature k p := by
    ext j
    simpa only [active p,true_and] using ledger p j
  have ac : 16≤L.active.card := by
    have sub : Finset.range 16⊆L.active := fun p hp=>active ⟨p,Finset.mem_range.mp hp⟩
    simpa using Finset.card_le_card sub
  have wanted : codes k ⊆ L.made := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    rw [←tags]; exact hL.2 _ (active p)
  have lb := generatedPrice k _ hL.1 wanted
  change L.active.card+(L.made.filter fun t=>2≤t.card).card≤_ at cost
  change 22≤C.gates.length
  omega
end PEqualNP.Outside.FourBank25014

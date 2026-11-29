import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19060
open scoped BigOperators
abbrev Label := Finset (Fin 8)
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

end PEqualNP.Outside.L_meta_19060

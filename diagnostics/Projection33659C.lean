import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33659
namespace TreeShape
open Finset

def Rooted {n : Nat} (par : Fin (n+1) → Fin (n+1)) (S : Finset (Fin (n+1))) (a : Fin (n+1)) : Prop :=
  a∈S ∧ ∀ i∈S, i≠a → i≠0 ∧ par i∈S
def Connected {n : Nat} (par : Fin (n+1) → Fin (n+1)) (S : Finset (Fin (n+1))) := ∃ a, Rooted par S a

theorem min_root {n par S a} (down : ∀ i : Fin (n+1), i≠0 → par i < i)
    (root : Rooted par S a) : ∀ i∈S, a ≤ i := by
  have aux : ∀ j : Nat, ∀ i : Fin (n+1), i.val=j → i∈S → a ≤ i := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro i hi mem
      by_cases h : i=a
      · exact h.ge
      · have up := root.2 i mem h
        have lower := down i up.1
        exact (ih (par i).val (hi ▸ lower) (par i) rfl up.2).trans lower.le
  exact fun i => aux i.val i rfl

theorem root_cross {n par S T a b} (down : ∀ i : Fin (n+1), i≠0 → par i < i)
    (rs : Rooted par S a) (rt : Rooted par T b) (ab : a ≤ b) :
    ∀ i, i∈S → i∈T → b∈S := by
  have aux : ∀ j : Nat, ∀ i : Fin (n+1), i.val=j → i∈S → i∈T → b∈S := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro i hi sm tm
      by_cases ib : i=b
      · exact ib ▸ sm
      have bi := min_root down rt i tm
      have ia : i≠a := fun eq => ib (le_antisymm (eq.symm ▸ ab) bi)
      have us := rs.2 i sm ia
      have ut := rt.2 i tm ib
      have lower := down i us.1
      exact ih _ (hi ▸ lower) _ rfl us.2 ut.2
  exact fun i => aux i.val i rfl

theorem union_ordered {n par S T a b} (down : ∀ i : Fin (n+1), i≠0 → par i < i)
    (rs : Rooted par S a) (rt : Rooted par T b) (ab : a ≤ b)
    (overlap : ∃ i, i∈S ∧ i∈T) : Rooted par (S∪T) a := by
  obtain ⟨j,js,jt⟩ := overlap
  have bs := root_cross down rs rt ab j js jt
  refine ⟨Finset.mem_union_left _ rs.1,?_⟩
  intro i hi ne
  rcases Finset.mem_union.mp hi with sm|tm
  · have up := rs.2 i sm ne
    exact ⟨up.1,Finset.mem_union_left _ up.2⟩
  · by_cases eq : i=b
    · have up := rs.2 i (eq.symm ▸ bs) ne
      exact ⟨up.1,Finset.mem_union_left _ up.2⟩
    · have up := rt.2 i tm eq
      exact ⟨up.1,Finset.mem_union_right _ up.2⟩

theorem union_connected {n par S T} (down : ∀ i : Fin (n+1), i≠0 → par i < i)
    (cs : Connected par S) (ct : Connected par T) (overlap : ∃ i, i∈S ∧ i∈T) :
    Connected par (S∪T) := by
  obtain ⟨a,rs⟩ := cs
  obtain ⟨b,rt⟩ := ct
  rcases le_total a b with ab|ba
  · exact ⟨a,union_ordered down rs rt ab overlap⟩
  · rw [Finset.union_comm]
    obtain ⟨i,s,t⟩ := overlap
    exact ⟨b,union_ordered down rt rs ba ⟨i,t,s⟩⟩

theorem combine {n α} [DecidableEq α] (par : Fin (n+1) → Fin (n+1))
    (down : ∀ i, i≠0 → par i < i) (core : Finset (Fin (n+1))) (root : Connected par core)
    (A : Finset α) (block : α → Finset (Fin (n+1)))
    (connected : ∀ x∈A, Connected par (block x))
    (touch : ∀ x∈A, ∃ i, i∈core ∧ i∈block x) :
    Connected par (core ∪ A.biUnion block) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using root
  | @insert x A hx ih =>
    have prev := ih (fun z hz => connected z (Finset.mem_insert_of_mem hz))
      (fun z hz => touch z (Finset.mem_insert_of_mem hz))
    have cx := connected x (Finset.mem_insert_self _ _)
    obtain ⟨i,ic,ix⟩ := touch x (Finset.mem_insert_self _ _)
    have out := union_connected down prev cx ⟨i,Finset.mem_union_left _ ic,ix⟩
    simpa [Finset.biUnion_insert,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using out

end TreeShape

namespace Lower

abbrev Edge (k : Nat) := Fin k × Fin k
def tag {k : Nat} (e : Edge k) := k+e.1.val*k+e.2.val

-- Given a decomposition of the subdivision, delete each edge-vertex by contracting it
-- onto the endpoint assigned to it. The bag cardinality cannot increase.
theorem contract_edges {k n : Nat} (E : Finset (Edge k))
    (par : Fin (n+1) → Fin (n+1)) (down : ∀ i, i≠0 → par i < i)
    (B : Fin (n+1) → Finset Nat) (owner : Nat → Nat)
    (isVertex : ∀ i : Fin k, owner i.val=i.val)
    (owns : ∀ e∈E, owner (tag e)=e.1.val)
    (inside : ∀ i, B i ⊆ (Finset.range k) ∪ E.image tag)
    (roots : ∀ v∈(Finset.range k) ∪ E.image tag, TreeShape.Connected par (Finset.univ.filter fun i => v∈B i))
    (incidence : ∀ e∈E, (∃ i, tag e∈B i ∧ e.1.val∈B i) ∧ (∃ i, tag e∈B i ∧ e.2.val∈B i)) :
    ∃ C : Fin (n+1) → Finset Nat,
      (∀ i, (C i).card ≤ (B i).card ∧ C i ⊆ Finset.range k) ∧
      (∀ v : Fin k, TreeShape.Connected par (Finset.univ.filter fun i => v.val∈C i)) ∧
      ∀ e∈E, ∃ i, e.1.val∈C i ∧ e.2.val∈C i := by
  classical
  let C (i : Fin (n+1)) := (B i).image owner
  let boxes (v : Nat) := Finset.univ.filter (fun i : Fin (n+1) => v∈B i)
  have own_mem {q : Nat} (mem : q∈(Finset.range k) ∪ E.image tag) : owner q < k := by
    rcases Finset.mem_union.mp mem with old|ed
    · have h := Finset.mem_range.mp old
      exact (isVertex ⟨q,h⟩).symm ▸ h
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ed
      rw [owns e he]
      exact e.1.isLt
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Finset.card_image_le,?_⟩
    intro v mem
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_range.mpr (own_mem (inside i hq))
  · intro v
    let A := E.filter (fun e => e.1=v)
    have vr : v.val∈(Finset.range k) ∪ E.image tag := Finset.mem_union_left _ (Finset.mem_range.mpr v.isLt)
    have conn := TreeShape.combine par down (boxes v.val) (roots _ vr) A (fun e => boxes (tag e))
    have cA : ∀ e∈A, TreeShape.Connected par (boxes (tag e)) := by
      intro e he
      exact roots _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1))
    have touch : ∀ e∈A, ∃ i, i∈boxes v.val ∧ i∈boxes (tag e) := by
      intro e he
      obtain ⟨he',ev⟩ := Finset.mem_filter.mp he
      obtain ⟨i,tagged,first⟩ := (incidence e he').1
      exact ⟨i,by simpa [boxes,ev] using first, by simpa [boxes] using tagged⟩
    have union := conn cA touch
    have eq : Finset.univ.filter (fun i => v.val∈C i) = boxes v.val ∪ A.biUnion (fun e => boxes (tag e)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_biUnion]
      constructor
      · intro vi
        obtain ⟨b,hb,ev⟩ := Finset.mem_image.mp vi
        rcases Finset.mem_union.mp (inside i hb) with raw|tagged
        · have h := Finset.mem_range.mp raw
          have bv : b=v.val := (isVertex ⟨b,h⟩).symm.trans ev
          exact Or.inl (by simpa [boxes,bv] using hb)
        · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp tagged
          have hv : e.1=v := Fin.ext ((owns e he).symm.trans ev)
          exact Or.inr ⟨e,Finset.mem_filter.mpr ⟨he,hv⟩,by simpa [boxes] using hb⟩
      · rintro (plain|⟨e,he,edge⟩)
        · exact Finset.mem_image.mpr ⟨v.val,by simpa [boxes] using plain,isVertex v⟩
        · obtain ⟨he',ev⟩ := Finset.mem_filter.mp he
          exact Finset.mem_image.mpr ⟨tag e,by simpa [boxes] using edge,(owns e he').trans (congrArg Fin.val ev)⟩
    exact eq.symm ▸ union
  · intro e he
    obtain ⟨i,ht,hv⟩ := (incidence e he).2
    exact ⟨i,Finset.mem_image.mpr ⟨_,ht,owns e he⟩,Finset.mem_image.mpr ⟨_,hv,isVertex _⟩⟩

end Lower
end PEqualNP.Outside.L_meta_33659

import PEqualNP.Defs

namespace PEqualNP.Outside.Flags707
open Finset

abbrev Pair (n : Nat) := Finset (Fin n) × Finset (Fin n)

def fiber {n : Nat} (C : Finset (Fin n)) : Finset (Pair n) :=
  (C.image (fun i => C.erase i)).product (Cᶜ.image (fun j => insert j C))

theorem fiber_mem {n : Nat} {C : Finset (Fin n)} {p : Pair n} :
    p ∈ fiber C ↔ ∃ i ∈ C, ∃ j ∉ C, p.1 = C.erase i ∧ p.2 = insert j C := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := (show p.1∈C.image (fun i=>C.erase i) ∧ p.2∈Cᶜ.image (fun j=>insert j C) from mem_product.mp h)
    obtain ⟨i,hi,ei⟩ := mem_image.mp ha
    obtain ⟨j,hj,ej⟩ := mem_image.mp hb
    exact ⟨i,hi,j,mem_compl.mp hj,ei.symm,ej.symm⟩
  · rintro ⟨i,hi,j,hj,ei,ej⟩
    exact mem_product.mpr ⟨mem_image.mpr ⟨i,hi,ei.symm⟩,mem_image.mpr ⟨j,mem_compl.mpr hj,ej.symm⟩⟩

theorem fsize {n : Nat} (C : Finset (Fin n)) : (fiber C).card = C.card * (n-C.card) := by
  have il : Set.InjOn (fun i => C.erase i) (C : Set (Fin n)) := by
    intro i hi j hj eq
    by_contra ne
    have ok : i ∈ C.erase j := mem_erase.mpr ⟨ne,hi⟩
    rw [←eq] at ok
    exact (mem_erase.mp ok).1 rfl
  have ir : Set.InjOn (fun j => insert j C) ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro i hi j hj eq
    have ok : i ∈ insert j C := eq ▸ mem_insert_self i C
    exact (mem_insert.mp ok).resolve_right (mem_compl.mp hi)
  rw [fiber, card_product,card_image_of_injOn il,card_image_of_injOn ir,card_compl,Fintype.card_fin]

theorem cross {n : Nat} (C D : Finset (Fin n)) (i j : Fin n) :
    (C \ D).card ≤ ((C.erase i) \ insert j D).card + 2 := by
  let H := C.erase i \ insert j D
  have sub : C \ D ⊆ insert i (insert j H) := by
    intro a ha
    obtain ⟨ac,ad⟩ := mem_sdiff.mp ha
    by_cases e : a=i
    · exact mem_insert.mpr (Or.inl e)
    by_cases f : a=j
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl f)))
    exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,ac⟩,fun t=> (mem_insert.mp t).elim f ad⟩))))
  have h := card_le_card sub
  have a := card_insert_le i (insert j H)
  have b := card_insert_le j H
  change (C \ D).card ≤ H.card + 2
  omega

theorem builds {k : Nat} (T : Finset (Finset (Fin (2*k+2))))
    (width : ∀ C∈T,C.card=k+1) (apart : ∀ C∈T,∀ D∈T,C≠D → 4≤(C \ D).card) :
    ∃ S : Finset (Pair (2*k+2)),
      (∀ p∈S,p.1.card=k ∧ p.2.card=k+2 ∧ p.1⊆p.2) ∧
      (∀ p∈S,∀ q∈S,(p.1 \ q.2).card≠1) ∧ S.card=T.card*(k+1)*(k+1) := by
  classical
  let S := T.biUnion fiber
  have sub {C : Finset (Fin (2*k+2))} {p : Pair (2*k+2)} (hp : p∈fiber C) : p.1⊆p.2 := by
    obtain ⟨i,hi,j,hj,a,b⟩ := fiber_mem.mp hp
    rw [a,b]
    exact (erase_subset _ _).trans (subset_insert _ _)
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    obtain ⟨C,hC,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,j,hj,a,b⟩ := fiber_mem.mp hp
    exact ⟨by rw [a,card_erase_of_mem hi,width _ hC];omega,
           by rw [b,card_insert_of_notMem hj,width _ hC],sub hp⟩
  · intro p hp q hq bad
    obtain ⟨C,hC,hp⟩ := mem_biUnion.mp hp
    obtain ⟨D,hD,hq⟩ := mem_biUnion.mp hq
    obtain ⟨i,hi,j,hj,a,b⟩ := fiber_mem.mp hp
    obtain ⟨i',hi',j',hj',a',b'⟩ := fiber_mem.mp hq
    rw [a,b'] at bad
    by_cases eq : C=D
    · subst D
      have s := (erase_subset i C).trans (subset_insert j' C)
      rw [sdiff_eq_empty_iff_subset.mpr s,card_empty] at bad
      omega
    · have h := cross C D i j'
      have high := apart _ hC _ hD eq
      omega
  · have dis : ∀ C∈T,∀ D∈T,C≠D → Disjoint (fiber C) (fiber D) := by
      intro C hC D hD ne
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨i,hi,j,hj,a,b⟩ := fiber_mem.mp hp
      obtain ⟨i',hi',j',hj',a',b'⟩ := fiber_mem.mp hq
      have sp := sub hp
      rw [a,b'] at sp
      have pay := cross C D i j'
      rw [sdiff_eq_empty_iff_subset.mpr sp,card_empty] at pay
      have high := apart _ hC _ hD ne
      omega
    change (T.biUnion fiber).card = _
    rw [card_biUnion (fun C hC D hD ne=>dis C hC D hD ne)]
    calc
      _ = ∑ _C ∈ T, (k+1)*(k+1) := by
        apply sum_congr rfl
        intro C hC
        rw [fsize,width _ hC]
        congr 1
        omega
      _ = _ := by simp [Nat.mul_assoc]

end PEqualNP.Outside.Flags707

import PEqualNP.Defs
namespace PEqualNP.Outside.Sweep32577
open Finset
variable {E : Type*} [DecidableEq E]

def frontier (N : E → Finset E) (U T : Finset E) : Finset E :=
  (U \ T) ∩ T.biUnion N

theorem mem_front {N : E → Finset E} {U T : Finset E} {x : E} :
    x∈frontier N U T ↔ x∈U ∧ x∉T ∧ ∃ y∈T,x∈N y := by
  simp [frontier,and_assoc]

theorem front_insert (N : E → Finset E) (U T : Finset E) (x : E) :
    frontier N U (insert x T) ⊆ (frontier N U T).erase x ∪ ((N x∩U) \ T) := by
  intro j hj
  obtain ⟨ju,jout,y,yt,jy⟩ := mem_front.mp hj
  have ne : j≠x := fun eq => jout (eq ▸ Finset.mem_insert_self _ _)
  have jt : j∉T := fun t => jout (Finset.mem_insert_of_mem t)
  rcases Finset.mem_insert.mp yt with eq|old
  · subst y
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨jy,ju⟩,jt⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨ne,mem_front.mpr ⟨ju,jt,y,old,jy⟩⟩))

noncomputable def pick (N : E→Finset E) (U T : Finset E) : Option E :=
  if h : (frontier N U T).Nonempty then some h.choose else
  if h : (U \ T).Nonempty then some h.choose else none

noncomputable def prefix (N : E→Finset E) (U : Finset E) : Nat → Finset E
  | 0 => ∅
  | k+1 => match pick N U (prefix N U k) with
    | none => prefix N U k
    | some x => insert x (prefix N U k)

theorem picked {N : E→Finset E} {U T : Finset E} {x : E} (h : pick N U T=some x) :
    x∈U \ T ∧ (x∈frontier N U T ∨ frontier N U T=∅) := by
  classical
  by_cases a : (frontier N U T).Nonempty
  · have eq : a.choose=x := Option.some.inj (by simpa [pick,a] using h)
    subst x
    have m := a.choose_spec
    exact ⟨(Finset.mem_inter.mp m).1,Or.inl m⟩
  · by_cases b : (U \ T).Nonempty
    · have eq : b.choose=x := Option.some.inj (by simpa [pick,a,b] using h)
      subst x
      exact ⟨b.choose_spec,Or.inr (Finset.not_nonempty_iff_eq_empty.mp a)⟩
    · simp [pick,a,b] at h

theorem stopped {N : E→Finset E} {U T : Finset E} (h : pick N U T=none) : U⊆T := by
  intro j ju
  by_contra jt
  have b : (U \ T).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨ju,jt⟩⟩
  by_cases a : (frontier N U T).Nonempty <;> simp [pick,a,b] at h

theorem prefix_count (N : E→Finset E) (U : Finset E) (k : Nat) :
    prefix N U k ⊆ U ∧ (prefix N U k).card=min k U.card := by
  induction k with
  | zero => simp [prefix]
  | succ k ih =>
    cases h : pick N U (prefix N U k) with
    | none =>
      have eq := Finset.Subset.antisymm ih.1 (stopped h)
      rw [prefix,h,eq]
      have len := ih.2
      rw [eq] at len
      exact ⟨Finset.Subset.rfl,by omega⟩
    | some x =>
      obtain ⟨xu,xt⟩ := Finset.mem_sdiff.mp (picked h).1
      have more := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨ih.1,fun eq => xt (eq ▸ xu)⟩)
      rw [prefix,h,Finset.card_insert_of_notMem xt]
      exact ⟨Finset.insert_subset_iff.mpr ⟨xu,ih.1⟩,by have := ih.2; omega⟩

theorem finish (N : E→Finset E) (U : Finset E) : prefix N U U.card=U := by
  have p := prefix_count N U U.card
  exact Finset.eq_of_subset_of_card_le p.1 (by simpa [p.2])

theorem prefix_front (N : E→Finset E) (U : Finset E)
    (sym : ∀ i j,i∈N j → j∈N i) (degree : ∀ j∈U,(N j∩U).card≤2) (k : Nat) :
    (frontier N U (prefix N U k)).card≤2 := by
  classical
  induction k with
  | zero => simp [prefix,frontier]
  | succ k ih =>
    let T := prefix N U k
    change (frontier N U T).card≤2 at ih
    cases h : pick N U T with
    | none => simpa [prefix,T,h] using ih
    | some x =>
      change (frontier N U (match pick N U T with | none => T | some y => insert y T)).card≤2
      rw [h]
      have f := picked h
      have xu := (Finset.mem_sdiff.mp f.1).1
      have cap := (Finset.card_le_card (front_insert N U T x)).trans (Finset.card_union_le _ _)
      rcases f.2 with active|empty
      · obtain ⟨_,_,y,yt,hxy⟩ := mem_front.mp active
        have yu := (prefix_count N U k).1 yt
        have yn : y∈N x∩U := Finset.mem_inter.mpr ⟨sym x y hxy,yu⟩
        have sub : (N x∩U)\T ⊆ (N x∩U).erase y := by
          intro v hv
          obtain ⟨vm,vt⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_erase.mpr ⟨fun eq => vt (eq ▸ yt),vm⟩
        have sz := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem yn] at sz
        rw [Finset.card_erase_of_mem active] at cap
        have deg := degree x xu
        omega
      · rw [empty] at cap
        have sz := Finset.card_le_card (Finset.sdiff_subset : (N x∩U)\T⊆N x∩U)
        have deg := degree x xu
        simpa using (show (frontier N U (insert x T)).card≤2 by simpa at cap; omega)

end PEqualNP.Outside.Sweep32577

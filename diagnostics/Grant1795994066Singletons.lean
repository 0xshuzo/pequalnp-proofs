import PEqualNP.Defs

namespace UnitObstruction
open Finset
def units {n t : Nat} (A : Fin n → Finset (Fin t)) :=
  univ.filter fun i => (A i).card=1
def many {t : Nat} (stock : Finset (Finset (Fin t))) :=
  stock.filter fun z => 2 ≤ z.card

lemma divide {n t : Nat} (A : Fin n → Finset (Fin t)) (ia : Function.Injective A)
    (stock : Finset (Finset (Fin t))) (images : ∀ i, A i ∈ insert ∅ stock) :
    n ≤ (units A).card + (many stock).card + 1 := by
  classical
  have coverage : (univ : Finset (Fin n)).image A ⊆
      insert ∅ ((units A).image A ∪ many stock) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rcases mem_insert.mp (images i) with empty | present
    · exact mem_insert.mpr (Or.inl empty)
    by_cases e : A i=∅
    · exact mem_insert.mpr (Or.inl e)
    by_cases h : (A i).card=1
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
    have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
    exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨present,by omega⟩))
  have h := card_le_card coverage
  have h1 := card_insert_le (∅ : Finset (Fin t)) ((units A).image A ∪ many stock)
  have h2 := card_union_le ((units A).image A) (many stock)
  rw [card_image_of_injective _ ia,card_univ,Fintype.card_fin] at h
  rw [card_image_of_injective _ ia] at h2
  omega

lemma scarce {n t : Nat} (R C : Fin n → Finset (Fin t)) (iC : Function.Injective C)
    (G : Fin n → Fin n → Bool) (x : Fin n) (hx : x ∈ units R)
    (color : Bool) (bound : (univ.filter fun j => G x j = color).card ≤ n/2)
    (stripe : ∀ j ∈ units C, R x ≠ C j → G x j = color) :
    (units C).card ≤ n/2+1 := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun j => G x j=color)
  by_cases yes : ∃ j, R x = C j
  · obtain ⟨i,hi⟩:=yes
    have sub : units C ⊆ insert i S := by
      intro j hj
      by_cases e : j=i
      · exact mem_insert.mpr (Or.inl e)
      apply mem_insert_of_mem
      apply mem_filter.mpr
      exact ⟨mem_univ _,stripe j hj (fun eq => e (iC (eq.symm.trans hi)))⟩
    have p := card_le_card sub
    have q := card_insert_le i S
    change S.card ≤ n/2 at bound
    omega
  · have sub : units C ⊆ S := fun j hj =>
      mem_filter.mpr ⟨mem_univ _,stripe j hj (fun e => yes ⟨j,e⟩)⟩
    exact (card_le_card sub).trans (Nat.le_succ_of_le bound)

theorem price {n t : Nat} (R C : Fin n → Finset (Fin t)) (ir : Function.Injective R)
    (ic : Function.Injective C) (stock : Finset (Finset (Fin t)))
    (actualR : ∀ i, R i ∈ insert ∅ stock) (actualC : ∀ i, C i ∈ insert ∅ stock)
    (G : Fin n → Fin n → Bool) (defaultRow : Fin n) (color : Fin n → Bool)
    (bal : ∀ i, i ≠ defaultRow → (univ.filter (fun j => G i j=color i)).card ≤ n/2)
    (sparse : ∀ i ∈ units R, ∀ j ∈ units C, R i ≠ C j → G i j = color i) :
    n ≤ (many stock).card + n/2 + 2 := by
  classical
  have qr := divide R ir stock actualR
  have qc := divide C ic stock actualC
  by_cases yes : ∃ i ∈ units R, i ≠ defaultRow
  · obtain ⟨i,hi,ne⟩ := yes
    have v := scarce R C ic G i hi (color i) (bal i ne) (sparse i hi)
    omega
  · have sub : units R ⊆ {defaultRow} := by
      intro i hi
      exact mem_singleton.mpr (by by_contra ne; exact yes ⟨i,hi,ne⟩)
    have z : (units R).card ≤ 1 := by simpa using card_le_card sub
    omega

end UnitObstruction

import PEqualNP.Defs
namespace SplitCodes
open Finset
lemma enough {m t : Nat} (A : Fin m → Finset (Fin t)) (one : Function.Injective A) :
    m ≤ ((univ : Finset (Fin m)).filter (fun i => (A i).Nonempty)).card+1 := by
  classical
  let R := (univ : Finset (Fin m)).filter (fun i => (A i).Nonempty)
  have sub : univ.image A ⊆ insert ∅ (R.image A) := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    by_cases e : (A i).Nonempty
    · exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)
    · exact mem_insert.mpr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp e))
  have h := (card_le_card sub).trans (card_insert_le _ _)
  simpa [card_image_of_injective _ one,R] using h

lemma products {m n t : Nat} (A : Fin m → Finset (Fin t)) (B : Fin n → Finset (Fin t))
    (one : Function.Injective A) (two : Function.Injective B) (apart : ∀i j, Disjoint (A i) (B j)) :
    Function.Injective (fun p : Fin m × Fin n => A p.1 ∪ B p.2) := by
  have left {i j k l} (eq : A i ∪ B j = A k ∪ B l) : A i ⊆ A k := by
    intro v hv
    have h : v∈A k ∪ B l := eq ▸ mem_union_left _ hv
    exact (mem_union.mp h).elim id (fun h => False.elim (disjoint_left.mp (apart i l) hv h))
  have right {i j k l} (eq : A i ∪ B j = A k ∪ B l) : B j ⊆ B l := by
    intro v hv
    have h : v∈A k ∪ B l := eq ▸ mem_union_right _ hv
    exact (mem_union.mp h).elim (fun h => False.elim (disjoint_left.mp (apart k j) h hv)) id
  intro p q eq
  exact Prod.ext (one (Subset.antisymm (left eq) (left eq.symm)))
    (two (Subset.antisymm (right eq) (right eq.symm)))

theorem compounds {m n t : Nat} (A : Fin m → Finset (Fin t)) (B : Fin n → Finset (Fin t))
    (one : Function.Injective A) (two : Function.Injective B) (apart : ∀i j, Disjoint (A i) (B j))
    (stock : Finset (Finset (Fin t))) (real : ∀i j, A i ∪ B j ∈ stock) :
    (m-1)*(n-1) ≤ (stock.filter fun s => 2≤s.card).card := by
  classical
  let R := (univ : Finset (Fin m)).filter (fun i => (A i).Nonempty)
  let S := (univ : Finset (Fin n)).filter (fun j => (B j).Nonempty)
  let F := fun p : Fin m × Fin n => A p.1 ∪ B p.2
  have sub : (R ×ˢ S).image F ⊆ stock.filter (fun s => 2≤s.card) := by
    intro T h
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp h
    obtain ⟨ri,sj⟩ := mem_product.mp ij
    obtain ⟨a,ha⟩ := (mem_filter.mp ri).2
    obtain ⟨b,hb⟩ := (mem_filter.mp sj).2
    apply mem_filter.mpr
    refine ⟨real i j,Finset.one_lt_card.mpr ⟨a,mem_union_left _ ha,b,mem_union_right _ hb,?_⟩⟩
    intro ax
    subst b
    exact disjoint_left.mp (apart i j) ha hb
  have h := card_le_card sub
  rw [card_image_of_injective _ (products A B one two apart),card_product] at h
  have r : m ≤ R.card+1 := enough A one
  have s : n ≤ S.card+1 := enough B two
  exact le_trans (Nat.mul_le_mul (show m-1≤R.card by omega) (show n-1≤S.card by omega)) h

theorem aboveCap {m n L size M : Nat} (hm : 2≤m) (hn : 2≤n) (wide : 64≤m*n)
    (reads : 2*(m*n)≤L+2) (shapes : (m-1)*(n-1)≤M) (wire : L+M≤size+1) :
    9*(m*n)<4*size := by
  obtain ⟨a,rfl⟩ : ∃a,m=a+2 := ⟨m-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃b,n=b+2 := ⟨n-2,by omega⟩
  have ha : a+2-1=a+1 := by omega
  have hb : b+2-1=b+1 := by omega
  simp only [ha,hb,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_succ] at *
  omega
end SplitCodes

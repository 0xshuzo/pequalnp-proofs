import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18397
open Finset

theorem sumPairs {α : Type*} [DecidableEq α] (S : Finset α) (v : α → ℕ) (k : ℕ)
    (two : 2 ≤ S.card) (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i + v j ≤ k) :
    2 * (∑ i ∈ S, v i) ≤ S.card * k := by
  classical
  have total {T : Finset α} (h : ∀ i∈T, 2*v i ≤ k) :
      2*(∑ i∈T, v i) ≤ T.card*k := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum h : (∑ i∈T, 2*v i) ≤ ∑ _i∈T, k)
  by_cases low : ∀ i∈S, 2*v i ≤ k
  · exact total low
  push_neg at low
  obtain ⟨i,hi,large⟩ := low
  have ecard := Finset.card_erase_of_mem hi
  have ne : (S.erase i).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,hj⟩ := ne
  obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
  have pay := pair i hi j js ji.symm
  have rem := total (T:=(S.erase i).erase j) (by
    intro x hx
    have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
    have h := pair x hx'.2 i hi hx'.1
    omega)
  have s1 := Finset.sum_erase_add S v hi
  have s2 := Finset.sum_erase_add (S.erase i) v hj
  have c2 := Finset.card_erase_of_mem hj
  have eq : S.card = ((S.erase i).erase j).card + 2 := by omega
  rw [eq, Nat.add_mul]
  omega

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def NoSquare (E : Finset (α × β)) : Prop :=
  ∀ p q l k, p ≠ q → l ≠ k → ¬ ((p,l)∈E ∧ (p,k)∈E ∧ (q,l)∈E ∧ (q,k)∈E)

theorem squareFreeDensity (A : Finset α) (B : Finset β) (F : Finset (α × β))
    (inBox : F ⊆ A ×ˢ B) (sq : NoSquare F) (two : 2 ≤ A.card) :
    2*F.card ≤ A.card*(B.card+1) := by
  classical
  let row (i : α) := (F.filter fun e => e.1=i).image Prod.snd
  have mem (i : α) (j : β) : j∈row i ↔ (i,j)∈F := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hf,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨fab,eq⟩ := Finset.mem_filter.mp hf
      change a=i at eq
      simpa [eq] using fab
    · intro h
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have rs (i : α) : row i ⊆ B := fun j hj =>
    (Finset.mem_product.mp (inBox ((mem i j).mp hj))).2
  have cards (i : α) : (row i).card = (F.filter fun e => e.1=i).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf eq
    exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) eq
  have hs : F.card = ∑ i∈A, (row i).card := by
    simp_rw [cards]
    exact Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (fun e he => (Finset.mem_product.mp (inBox he)).1)
  rw [hs]
  apply sumPairs A _ _ two
  intro i _ j _ ij
  have hint : ((row i) ∩ (row j)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨ia,ja⟩ := Finset.mem_inter.mp ha
    obtain ⟨ib,jb⟩ := Finset.mem_inter.mp hb
    exact sq i j a b ij ne ⟨(mem i a).mp ia,(mem i b).mp ib,(mem j a).mp ja,(mem j b).mp jb⟩
  have un : (row i ∪ row j) ⊆ B := Finset.union_subset (rs i) (rs j)
  have u := Finset.card_le_card un
  have iden := Finset.card_union_add_card_inter (row i) (row j)
  omega

theorem rowCoverWithHoles (A : Finset α) (B : Finset β) (F : Finset (α × β))
    (inBox : F ⊆ A ×ˢ B) (sq : NoSquare F) (small : A.card ≤ B.card) :
    F.card + A.card ≤ A.card + B.card + ((A ×ˢ B) \ F).card := by
  classical
  have span := Finset.card_sdiff_add_card_eq_card inBox
  rw [Finset.card_product] at span
  by_cases h : 2 ≤ A.card
  · have count := squareFreeDensity A B F inBox sq h
    rw [Nat.mul_add, Nat.mul_one] at count
    omega
  · have z : A.card=0 ∨ A.card=1 := by omega
    rcases z with z|z <;> rw [z] at span ⊢ <;> simp at span ⊢ <;> omega

end PEqualNP.Outside.L_meta_18397

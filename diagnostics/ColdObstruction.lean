import Mathlib
import PEqualNP.Defs

namespace CrownPair17394
abbrev V := Fin 8
def edge (i j : V) : Bool := decide (i.val / 4 = j.val / 4 ∧ i.val % 4 ≠ j.val % 4)
def safe (R : Finset V) : Finset V := Finset.univ.filter (fun j => ∀ i ∈ R, edge i j = false)
def nbr (R : Finset V) (j : V) : Finset V := R.filter (fun i => edge i j = true)
def three (R : Finset V) : Finset V := Finset.univ.filter (fun j => (nbr R j).card = 3)

theorem another : ∀ i j : V, edge i j = true → ∃ k : V, k ≠ j ∧ edge i k = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem shape : ∀ R : Finset V, 3 ≤ R.card → 3 ≤ (safe R).card →
    (R.card = 3 ∧ ∃ j : V, (nbr R j).card = 3) ∨
    (R.card = 4 ∧ (three R).card = 4 ∧ ∀ i ∈ R, ∃ j ∈ three R, edge i j = false) := by decide +kernel

theorem coldImpossible {A : Type} [DecidableEq A] (dual : A → A) (hinj : Function.Injective dual)
    (row col : V → Finset A)
    (rowAnti : ∀ i j, row i ⊆ row j → i = j) (colAnti : ∀ i j, col i ⊆ col j → i = j)
    (R S : Finset V) (a b : V → A)
    (rr : ∀ i ∈ R, row i = {a i}) (ss : ∀ j ∈ S, col j = {b j})
    (rs : 3 ≤ R.card) (cs : 3 ≤ S.card)
    (first : ∀ i j, edge i j = true → ∃ x ∈ row i, dual x ∈ col j)
    (small : R.card = 3 → ∀ j, (col j).card ≤ 2)
    (large : ∀ J : Finset V, J.card = 4 → (∀ j ∈ J, 3 ≤ (col j).card) →
      ∃ t : A, ∀ j ∈ J, t ∈ col j ∧ (col j).card = 3) : False := by
  classical
  have forced (i j : V) (hi : i ∈ R) (e : edge i j = true) : dual (a i) ∈ col j := by
    obtain ⟨x,hx,h⟩ := first i j e
    rw [rr i hi, Finset.mem_singleton] at hx
    simpa only [hx] using h
  have free : S ⊆ safe R := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro i hi
    cases e : edge i j with
    | false => rfl
    | true =>
      obtain ⟨k,kj,ek⟩ := another i j e
      have h := forced i j hi e
      rw [ss j hj,Finset.mem_singleton] at h
      have s : col j ⊆ col k := by
        rw [ss j hj,Finset.singleton_subset_iff,←h]
        exact forced i k hi ek
      exact (kj (colAnti j k s).symm).elim
  let marks (j : V) := (nbr R j).image (fun i => dual (a i))
  have inside (j : V) : marks j ⊆ col j := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact forced i j (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have card (j : V) : (marks j).card = (nbr R j).card := by
    apply Finset.card_image_of_injOn
    intro i hi k hk eq
    apply rowAnti i k
    rw [rr i (Finset.mem_filter.mp hi).1,rr k (Finset.mem_filter.mp hk).1,hinj eq]
  rcases shape R rs (le_trans cs (Finset.card_le_card free)) with ⟨n,j,hj⟩ | ⟨_,ct,miss⟩
  · have m := Finset.card_le_card (inside j)
    rw [card j,hj] at m
    have u := small n j
    omega
  · have low (j : V) (hj : j ∈ three R) : 3 ≤ (col j).card := by
      have h := Finset.card_le_card (inside j)
      rwa [card j,(Finset.mem_filter.mp hj).2] at h
    obtain ⟨t,ht⟩ := large _ ct low
    have eq (j : V) (hj : j ∈ three R) : marks j = col j := by
      apply Finset.eq_of_subset_of_card_le (inside j)
      rw [card j,(Finset.mem_filter.mp hj).2,(ht j hj).2]
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (three R).card)
    have h := (ht j hj).1
    rw [←eq j hj] at h
    obtain ⟨i,hi,hit⟩ := Finset.mem_image.mp h
    obtain ⟨k,hk,absent⟩ := miss i (Finset.mem_filter.mp hi).1
    have h := (ht k hk).1
    rw [←eq k hk] at h
    obtain ⟨l,hl,same⟩ := Finset.mem_image.mp h
    have il : i = l := by
      apply rowAnti i l
      rw [rr i (Finset.mem_filter.mp hi).1,rr l (Finset.mem_filter.mp hl).1,hinj (hit.trans same.symm)]
    have ep := (Finset.mem_filter.mp hl).2
    rw [←il,absent] at ep
    contradiction
end CrownPair17394

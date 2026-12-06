import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_672

open Finset

theorem main (n l g e d : ℕ) (A B : Finset (Finset (Fin n))) (W : Finset (Fin n)) (φ : Fin n)
    (γ : Fin d → Fin n) (x y : Fin d → Finset (Fin n))
    (hA : ∀ a ∈ A, a.card = l) (hB : ∀ b ∈ B, b.card = l + g)
    (hfree : ∀ a ∈ A, ∀ b ∈ B, (a \ b).card ≠ 1)
    (hW : W.card = l + e) (hφ : φ ∈ W) (hinj : Function.Injective γ)
    (h : ∀ j : Fin d, γ j ∉ W ∧ x j ∈ A ∧ y j ∈ B ∧ x j ⊆ insert (γ j) (W.erase φ) ∧
      insert (γ j) (W.erase φ) ⊆ y j ∧ γ j ∈ x j) :
    d ≤ g - e + 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · omega
  have hWcard : (W.erase φ).card = l + e - 1 := by
    rw [card_erase_of_mem hφ, hW]

  have key : ∀ j k : Fin d, j ≠ k → γ j ∈ y k := by
    intro j k hjk
    by_contra hmem
    have hsub : x j \ y k ⊆ {γ j} := by
      intro z hz
      rw [mem_singleton]
      have hz1 : z ∈ x j := (mem_sdiff.mp hz).1
      have hz2 : z ∉ y k := (mem_sdiff.mp hz).2
      have hz3 : z ∈ insert (γ j) (W.erase φ) := (h j).2.2.2.1 hz1
      rcases mem_insert.mp hz3 with rfl | hz4
      · rfl
      · exact absurd (h k |>.2.2.2.2.1 (mem_insert_of_mem hz4)) hz2
    have hcont : (x j \ y k).card = 1 := by
      have hmemj : γ j ∈ x j \ y k := mem_sdiff.mpr ⟨(h j).2.2.2.2.2, hmem⟩
      refine le_antisymm ?_ ?_
      · calc (x j \ y k).card ≤ ({γ j} : Finset (Fin n)).card := card_le_card hsub
          _ = 1 := card_singleton _
      · rw [← card_singleton (γ j)]
        exact card_le_card fun z hz => by rw [mem_singleton] at hz; rw [hz]; exact hmemj
    exact hfree (x j) (h j).2.1 (y k) (h k).2.2.1 hcont

  have hcover : ∀ k : Fin d, (W.erase φ) ∪ (univ.image γ) ⊆ y k := by
    intro k z hz
    rcases mem_union.mp hz with hz | hz
    · exact h k |>.2.2.2.2.1 (mem_insert_of_mem hz)
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hz
      by_cases hjk : j = k
      · subst hjk
        exact h j |>.2.2.2.2.1 (mem_insert_self _ _)
      · exact key j k hjk

  have hdisj : Disjoint (W.erase φ) (univ.image γ) := by
    rw [disjoint_left]
    intro z hz hz2
    obtain ⟨j, -, rfl⟩ := mem_image.mp hz2
    exact (h j).1 (mem_of_mem_erase hz)
  have himg : (univ.image γ).card = d := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hy0 : (y ⟨0, hd⟩).card = l + g := hB _ (h ⟨0, hd⟩).2.2.1
  have hsum : (W.erase φ).card + (univ.image γ).card ≤ (y ⟨0, hd⟩).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (hcover ⟨0, hd⟩)
  rw [himg, hWcard, hy0] at hsum
  omega

end PEqualNP.Outside.L_clb_672

theorem PEqualNP.Outside.L_clb_672 : (∀ (n l g e d : ℕ) (A B : Finset (Finset (Fin n))) (W : Finset (Fin n)) (φ : Fin n) (γ : Fin d → Fin n)
    (x y : Fin d → Finset (Fin n)),
  (∀ a ∈ A, a.card = l) → (∀ b ∈ B, b.card = l + g) →
  (∀ a ∈ A, ∀ b ∈ B, (a \ b).card ≠ 1) →
  W.card = l + e → φ ∈ W → Function.Injective γ →
  (∀ j : Fin d, γ j ∉ W ∧ x j ∈ A ∧ y j ∈ B ∧ x j ⊆ insert (γ j) (W.erase φ) ∧
    insert (γ j) (W.erase φ) ⊆ y j ∧ γ j ∈ x j) →
  d ≤ g - e + 1) := by
  intro n l g e d A B W φ γ x y hA hB hfree hW hφ hinj h
  exact PEqualNP.Outside.L_clb_672.main n l g e d A B W φ γ x y hA hB hfree hW hφ hinj h

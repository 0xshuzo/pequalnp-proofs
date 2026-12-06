import Mathlib
import PEqualNP.Defs
theorem PEqualNP.Outside.L_clb_671 : (
  ∀ (n l g e d : ℕ) (A B : Finset (Finset (Fin n))) (W : Finset (Fin n)) (γ : Fin n) (φ : Fin d → Fin n)
      (x y : Fin d → Finset (Fin n)),
    (∀ a ∈ A, a.card = l) → (∀ b ∈ B, b.card = l + g) →
    (∀ a ∈ A, ∀ b ∈ B, (a \ b).card ≠ 1) →
    W.card = l + e → γ ∉ W → Function.Injective φ →
    (∀ j : Fin d, φ j ∈ W ∧ x j ∈ A ∧ y j ∈ B ∧ x j ⊆ insert γ (W.erase (φ j)) ∧
      insert γ (W.erase (φ j)) ⊆ y j ∧ φ j ∉ y j) →
    d ≤ e + 1
  ) := by
  intro n l g e d A B W γ φ x y hA hB hfree hW hγ hφ hj

  have hout : ∀ j k : Fin d, φ k ∉ x j := by
    intro j k hk
    by_cases hjk : j = k
    · subst hjk
      have h1 := (hj j).2.2.2.1 hk
      simp at h1
      exact hγ (h1 ▸ (hj j).1)
    · have hsing : x j \ y k = {φ k} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨hk, (hj k).2.2.2.2.2⟩, ?_⟩
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzx, hzy⟩
        have h1 := (hj j).2.2.2.1 hzx
        by_contra hne
        apply hzy
        apply (hj k).2.2.2.2.1
        simp at h1 ⊢
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨hne, h1.2⟩
      exact hfree _ (hj j).2.1 _ (hj k).2.2.1 (by rw [hsing]; simp)
  by_contra hlt0
  have hlt : e + 1 < d := Nat.lt_of_not_le hlt0
  have hd0 : 0 < d := by omega
  set j0 : Fin d := ⟨0, hd0⟩
  set Φ : Finset (Fin n) := Finset.univ.image φ
  have hΦcard : Φ.card = d := by
    rw [Finset.card_image_of_injective _ hφ]; simp
  have hΦW : Φ ⊆ insert γ W := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_insert_of_mem (hj k).1
  have hsub : x j0 ⊆ insert γ W \ Φ := by
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · have h1 := (hj j0).2.2.2.1 hz
      simp at h1 ⊢
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1.2
    · intro hzΦ
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hzΦ
      exact hout j0 k hz
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_sdiff_add_card_eq_card hΦW
  have hc3 : (insert γ W).card = l + e + 1 := by
    rw [Finset.card_insert_of_notMem hγ, hW]
  have hc4 := hA _ (hj j0).2.1
  omega

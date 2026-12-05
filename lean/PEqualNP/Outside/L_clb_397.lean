import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_397 : (
  ∀ (v x : ℕ) (T : Finset (Finset (Fin v))) (B : Fin 3 → Finset (Fin v)),
    2 ≤ x → x.choose 2 ≤ (T ∩ (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2).card →
    x ≤ (T.biUnion id ∩ (Finset.univ : Finset (Fin 3)).biUnion B).card
  ) := by
  intro v x T B hx h
  set S := T.biUnion id ∩ (Finset.univ : Finset (Fin 3)).biUnion B with hS
  have hsub : (T ∩ (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2)
      ⊆ S.powersetCard 2 := by
    intro e he
    rw [Finset.mem_inter, Finset.mem_biUnion] at he
    obtain ⟨heT, i, -, hei⟩ := he
    rw [Finset.mem_powersetCard] at hei ⊢
    refine ⟨?_, hei.2⟩
    intro a ha
    rw [hS, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_biUnion]
    exact ⟨⟨e, heT, ha⟩, ⟨i, Finset.mem_univ _, hei.1 ha⟩⟩
  have hc := (Finset.card_le_card hsub).trans_eq' rfl
  rw [Finset.card_powersetCard] at hc
  have h2 : x.choose 2 ≤ S.card.choose 2 := h.trans hc
  by_contra hlt
  rw [not_le] at hlt
  have hmono : S.card.choose 2 ≤ (x - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hsucc : x.choose 2 = (x - 1).choose 2 + (x - 1) := by
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  omega

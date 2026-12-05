import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_398 : ∀ (v : ℕ) (T : Finset (Finset (Fin v))) (B : Fin 3 → Finset (Fin v)),
  (∀ e ∈ T, e.card ≤ 2) →
  (T.biUnion id \ (Finset.univ : Finset (Fin 3)).biUnion B).card ≤
    2 * (T \ (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2).card := by
  intro v T B hT
  set P := (Finset.univ : Finset (Fin 3)).biUnion fun i => (B i).powersetCard 2 with hP
  have hsub : T.biUnion id \ (Finset.univ : Finset (Fin 3)).biUnion B ⊆ (T \ P).biUnion id := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hx
    obtain ⟨⟨e, heT, hxe⟩, hxU⟩ := hx
    rw [Finset.mem_biUnion]
    refine ⟨e, ?_, hxe⟩
    rw [Finset.mem_sdiff]
    refine ⟨heT, ?_⟩
    intro heP
    rw [hP, Finset.mem_biUnion] at heP
    obtain ⟨i, _, hi⟩ := heP
    rw [Finset.mem_powersetCard] at hi
    apply hxU
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, hi.1 hxe⟩
  calc (T.biUnion id \ (Finset.univ : Finset (Fin 3)).biUnion B).card
      ≤ ((T \ P).biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ T \ P, (id e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ T \ P, 2 := by
        apply Finset.sum_le_sum
        intro e he
        exact hT e (Finset.mem_sdiff.mp he).1
    _ = 2 * (T \ P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

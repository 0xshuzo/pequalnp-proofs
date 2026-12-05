import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24553 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin (k + 1) → Fin n),
    (∀ i j : Fin (k + 1), i ≠ j → adj (f i) (f j) = true) →
    ¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n k adj f hf
  rintro ⟨c, hc⟩
  have hinj : Function.Injective (fun i => c (f i)) := by
    intro i j hij
    by_contra hne
    exact hc (f i) (f j) (hf i j hne) hij
  have := Fintype.card_le_of_injective _ hinj
  simp at this

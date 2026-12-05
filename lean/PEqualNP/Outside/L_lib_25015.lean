import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25015 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (f : Fin 4 → Fin n),
    (∀ u, adj u u = false) →
    (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
       ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    (∀ i j, i ≠ j → adj (f i) (f j) = true) →
    ∀ a b, adj a b = true → (∃ i, f i = a) ∧ (∃ j, f j = b)
  ) := by
  intro n adj f _hloop hcrit hclique a b hab
  have key : ∀ (c : Fin n → Fin 3), (∀ i j : Fin 4, i ≠ j → c (f i) ≠ c (f j)) → False := by
    intro c hc
    have hinj : Function.Injective (fun i => c (f i)) := by
      intro i j h
      by_contra hne
      exact hc i j hne h
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  obtain ⟨c, hc⟩ := hcrit a b hab
  constructor
  · by_contra h
    push Not at h
    exact key c fun i j hij => hc (f i) (f j) (hclique i j hij)
      (fun ⟨h1, _⟩ => h i h1) (fun ⟨_, h2⟩ => h j h2)
  · by_contra h
    push Not at h
    exact key c fun i j hij => hc (f i) (f j) (hclique i j hij)
      (fun ⟨_, h2⟩ => h j h2) (fun ⟨h1, _⟩ => h i h1)

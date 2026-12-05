import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25033 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c c' : Fin n → Fin 3),
  (∀ u v, adj u v = true → c u ≠ c v) → (∀ u v, adj u v = true → c' u ≠ c' v) →
  (∀ x, c x = 2 ↔ c' x = 2) →
  (∀ x, c x ≠ c' x → (c x = 0 ∧ c' x = 1) ∨ (c x = 1 ∧ c' x = 0)) ∧
  (∀ u v, adj u v = true → c u ≠ 2 → c v ≠ 2 → (c u = c' u ↔ c v = c' v)) := by
  intro n adj c c' proper proper' third
  have swap : ∀ a b : Fin 3, (a = 2 ↔ b = 2) → a ≠ b →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  have edge : ∀ a b p q : Fin 3, a ≠ b → p ≠ q → a ≠ 2 → b ≠ 2 →
      p ≠ 2 → q ≠ 2 → (a = p ↔ b = q) := by decide
  constructor
  · intro x h
    exact swap _ _ (third x) h
  · intro u v huv hu hv
    exact edge _ _ _ _ (proper u v huv) (proper' u v huv) hu hv
      (fun h => hu ((third u).mpr h)) (fun h => hv ((third v).mpr h))

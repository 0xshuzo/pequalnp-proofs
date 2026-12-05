import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_25014 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (v : Fin n) (c : Fin n → Fin 3),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  (∀ x y, x ≠ v → y ≠ v → adj x y = true → c x ≠ c y) →
  ∀ k : Fin 3, ∃ y, adj v y = true ∧ c y = k) := by
  intro n adj v c hsym hirr hno hprop k
  refine Classical.byContradiction fun hne => hno ⟨fun u => if u = v then k else c u, ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst hx
    by_cases hy : y = x
    · subst hy
      rw [hirr] at hxy
      exact Bool.noConfusion hxy
    · simp only [↓reduceIte, hy]
      intro hEq
      exact hne ⟨y, hxy, hEq.symm⟩
  · by_cases hy : y = v
    · subst hy
      simp only [hx, ↓reduceIte]
      intro hEq
      rw [hsym] at hxy
      exact hne ⟨x, hxy, hEq⟩
    · simp only [hx, hy, ↓reduceIte]
      exact hprop x y hx hy hxy

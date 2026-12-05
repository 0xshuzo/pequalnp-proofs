import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24581 : ∀ (m : ℕ) (g : Fin 3 → Fin 3) (c : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3),
  (∀ x : Fin 3 × Fin 3 × Fin (m + 1), c x = x.1 ∨ c x = g x.1) →
  ∀ σ : Equiv.Perm (Fin 3), c ≠ (fun x => σ x.2.1) := by
  intro m g c allowed σ eq
  have covers (z : Fin 3) : z = 0 ∨ z = g 0 := by
    have h := allowed (0, σ.symm z, 0)
    rw [eq] at h
    simpa using h
  have missing : ∀ w : Fin 3, ¬ ∀ z : Fin 3, z = 0 ∨ z = w := by decide
  exact missing _ covers

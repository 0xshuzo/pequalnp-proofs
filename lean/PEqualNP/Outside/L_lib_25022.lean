import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25022 : ∀ j : ℕ, ¬ ∃ b : Fin (2 * j + 1) → Bool,
  ∀ u v : Fin (2 * j + 1), (u.val + 1) % (2 * j + 1) = v.val → b u ≠ b v := by
  intro j ⟨b, hb⟩
  have hstep : ∀ k (hk : k < 2 * j + 1), b ⟨k, hk⟩ = if k % 2 = 0 then b ⟨0, by omega⟩ else !(b ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hne := hb ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by dsimp; exact Nat.mod_eq_of_lt hk)
      rw [hprev] at hne
      by_cases hpar : k % 2 = 0
      · have hpar' : (k + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte] at hne
        simp only [hpar', ↓reduceIte]
        cases h0 : b ⟨0, by omega⟩ <;> cases h1 : b ⟨k + 1, hk⟩ <;> simp_all
      · have hpar' : (k + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hne
        simp only [hpar', ↓reduceIte]
        cases h0 : b ⟨0, by omega⟩ <;> cases h1 : b ⟨k + 1, hk⟩ <;> simp_all
  have hlast := hstep (2 * j) (by omega)
  have hpar : (2 * j) % 2 = 0 := by omega
  simp only [hpar, ↓reduceIte] at hlast
  have hwrap := hb ⟨2 * j, by omega⟩ ⟨0, by omega⟩ (by dsimp; exact Nat.mod_self (2 * j + 1))
  exact hwrap hlast

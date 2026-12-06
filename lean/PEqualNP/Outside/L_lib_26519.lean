import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26519 : (let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [0, 7], [1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  refine ⟨fun i => 2 * (i % 4), fun i => 2 * (i % 4) + 1, rfl, rfl, ?_, ?_⟩
  · have step : ∀ k : Fin 4,
        2 * ((k.val + 1) % 4) ∈ N.getD (2 * k.val) [] ∧
        2 * ((k.val + 1) % 4) + 1 ∈ N.getD (2 * k.val + 1) [] := by
      decide +kernel
    intro i
    simpa only [Nat.mod_add_mod] using step ⟨i % 4, Nat.mod_lt i (by decide)⟩
  · intro i j
    dsimp
    omega

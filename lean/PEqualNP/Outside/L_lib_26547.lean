import Mathlib.Data.Nat.Basic

theorem PEqualNP.Outside.L_lib_26547 :
    let N : List (List ℕ) := [[1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [0, 8, 9], [0, 1, 9], [0, 1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  let p : ℕ → ℕ := fun i => [0, 2, 5, 7].getD (i % 4) 0
  let q : ℕ → ℕ := fun i => [4, 6, 8, 1].getD (i % 4) 4
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · have step : ∀ k : Fin 4, p (k.val + 1) ∈ N.getD (p k.val) [] ∧
        q (k.val + 1) ∈ N.getD (q k.val) [] := by decide
    intro i
    have h := step ⟨i % 4, Nat.mod_lt _ (by decide)⟩
    have eq : (i % 4 + 1) % 4 = (i + 1) % 4 := by omega
    simpa only [p, q, eq, Nat.mod_mod] using h
  · have disj : ∀ a b : Fin 4, p a.val ≠ q b.val := by decide
    intro i j
    simpa only [p, q, Nat.mod_mod] using
      disj ⟨i % 4, Nat.mod_lt _ (by decide)⟩ ⟨j % 4, Nat.mod_lt _ (by decide)⟩

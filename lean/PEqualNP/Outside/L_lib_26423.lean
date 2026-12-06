import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26423 : (let N : List (List ℕ) := [[1, 3], [2, 5], [0, 3, 7], [1, 4], [1, 2], [2, 6], [0, 2], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  let a : Fin 3 → ℕ := fun t => [3, 4, 2].getD t.val 0
  let b : Fin 4 → ℕ := fun t => [5, 6, 0, 1].getD t.val 0
  let step₃ : ℕ → Fin 3 := Nat.rec 0 (fun _ t => t + 1)
  let step₄ : ℕ → Fin 4 := Nat.rec 0 (fun _ t => t + 1)
  refine ⟨fun i => a (step₃ i), fun i => b (step₄ i), rfl, rfl, ?_, ?_⟩
  · intro i
    exact (show ∀ (s : Fin 3) (t : Fin 4),
      a (s + 1) ∈ N.getD (a s) [] ∧ b (t + 1) ∈ N.getD (b t) []
      from by decide +kernel) (step₃ i) (step₄ i)
  · intro i j
    exact (show ∀ s t, a s ≠ b t from by decide +kernel) (step₃ i) (step₄ j)

import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_26464 : (let N : List (List ℕ) := [[2, 4, 5], [2, 3], [4, 5, 6, 7], [0, 5], [1, 5], [0, 8], [3, 5], [5, 6], [1, 2]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  refine ⟨fun i => if i % 2 = 0 then 0 else 5,
    fun i => if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 4,
    rfl, rfl, ?_, ?_⟩
  · intro i
    constructor
    · by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (i + 1) % 2 = 0 := by omega
        simp [h, h1]
    · by_cases h0 : i % 3 = 0
      · have h2 : (i + 1) % 3 = 1 := by omega
        simp [h0, h2]
      · by_cases h1 : i % 3 = 1
        · have h2 : (i + 1) % 3 ≠ 0 := by omega
          have h3 : (i + 1) % 3 ≠ 1 := by omega
          simp [h1, h2, h3]
        · have h2 : (i + 1) % 3 = 0 := by omega
          simp [h0, h1, h2]
  · intro i j
    dsimp only
    split <;> split <;> (try split) <;> decide

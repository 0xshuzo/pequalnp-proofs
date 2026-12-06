import PEqualNP.Defs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26528 : (
  let N : List (List ℕ) := [[3, 4], [0, 4], [0, 3], [2, 5], [1, 5], [1, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  refine ⟨fun i => if i % 3 = 0 then 1 else if i % 3 = 1 then 0 else 4,
          fun i => if i % 2 = 0 then 2 else 3, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro i
    have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have h2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
    constructor
    · rcases h3 with h | h | h
      · have h1 : (i + 1) % 3 = 1 := by omega
        simp [h, h1]
      · have h1 : (i + 1) % 3 = 2 := by omega
        simp [h, h1]
      · have h1 : (i + 1) % 3 = 0 := by omega
        simp [h, h1]
    · rcases h2 with h | h
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h1 : (i + 1) % 2 = 0 := by omega
        simp [h, h1]
  · intro i j
    have h3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have h2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases h3 with h | h | h <;> rcases h2 with g | g <;> simp [h, g]

import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28068

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem core (a b : ℕ → Prop) (ha0 : a 0) (hb0 : b 1)
    (hca : ∀ v, a v → ∃ w ∈ ([[2, 9, 16], [2, 3, 4, 5, 6, 7, 8], [3, 9, 10], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]] : List (List ℕ)).getD v [], a w)
    (hcb : ∀ v, b v → ∃ w ∈ ([[2, 9, 16], [2, 3, 4, 5, 6, 7, 8], [3, 9, 10], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]] : List (List ℕ)).getD v [], b w)
    (hd : ∀ v, a v → b v → False) : False := by
  have ca0 : a 0 → a 2 ∨ a 9 ∨ a 16 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 0 h
    change w ∈ ([2, 9, 16] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca1 : a 1 → a 2 ∨ a 3 ∨ a 4 ∨ a 5 ∨ a 6 ∨ a 7 ∨ a 8 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 1 h
    change w ∈ ([2, 3, 4, 5, 6, 7, 8] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (Or.inl hw'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw'))))))
  have ca2 : a 2 → a 3 ∨ a 9 ∨ a 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 2 h
    change w ∈ ([3, 9, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca3 : a 3 → a 4 ∨ a 10 ∨ a 11 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 3 h
    change w ∈ ([4, 10, 11] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca4 : a 4 → a 5 ∨ a 11 ∨ a 12 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 4 h
    change w ∈ ([5, 11, 12] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca5 : a 5 → a 6 ∨ a 12 ∨ a 13 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 5 h
    change w ∈ ([6, 12, 13] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca6 : a 6 → a 7 ∨ a 13 ∨ a 14 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 6 h
    change w ∈ ([7, 13, 14] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca7 : a 7 → a 8 ∨ a 14 ∨ a 15 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 7 h
    change w ∈ ([8, 14, 15] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca8 : a 8 → a 0 ∨ a 15 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 8 h
    change w ∈ ([0, 15] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca9 : a 9 → a 10 ∨ a 16 ∨ a 17 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 9 h
    change w ∈ ([10, 16, 17] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca10 : a 10 → a 11 ∨ a 17 ∨ a 18 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 10 h
    change w ∈ ([11, 17, 18] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca11 : a 11 → a 12 ∨ a 18 ∨ a 19 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 11 h
    change w ∈ ([12, 18, 19] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca12 : a 12 → a 13 ∨ a 19 ∨ a 20 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 12 h
    change w ∈ ([13, 19, 20] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca13 : a 13 → a 14 ∨ a 20 ∨ a 21 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 13 h
    change w ∈ ([14, 20, 21] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca14 : a 14 → a 15 ∨ a 21 ∨ a 22 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 14 h
    change w ∈ ([15, 21, 22] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca15 : a 15 → a 0 ∨ a 22 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 15 h
    change w ∈ ([0, 22] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca16 : a 16 → a 1 ∨ a 17 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 16 h
    change w ∈ ([1, 17] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca17 : a 17 → a 1 ∨ a 18 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 17 h
    change w ∈ ([1, 18] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca18 : a 18 → a 1 ∨ a 19 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 18 h
    change w ∈ ([1, 19] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca19 : a 19 → a 1 ∨ a 20 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 19 h
    change w ∈ ([1, 20] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca20 : a 20 → a 1 ∨ a 21 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 20 h
    change w ∈ ([1, 21] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca21 : a 21 → a 1 ∨ a 22 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 21 h
    change w ∈ ([1, 22] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca22 : a 22 → a 0 ∨ a 1 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 22 h
    change w ∈ ([0, 1] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb0 : b 0 → b 2 ∨ b 9 ∨ b 16 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 0 h
    change w ∈ ([2, 9, 16] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb1 : b 1 → b 2 ∨ b 3 ∨ b 4 ∨ b 5 ∨ b 6 ∨ b 7 ∨ b 8 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 1 h
    change w ∈ ([2, 3, 4, 5, 6, 7, 8] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (Or.inl hw'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw'))))))
  have cb2 : b 2 → b 3 ∨ b 9 ∨ b 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 2 h
    change w ∈ ([3, 9, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb3 : b 3 → b 4 ∨ b 10 ∨ b 11 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 3 h
    change w ∈ ([4, 10, 11] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb4 : b 4 → b 5 ∨ b 11 ∨ b 12 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 4 h
    change w ∈ ([5, 11, 12] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb5 : b 5 → b 6 ∨ b 12 ∨ b 13 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 5 h
    change w ∈ ([6, 12, 13] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb6 : b 6 → b 7 ∨ b 13 ∨ b 14 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 6 h
    change w ∈ ([7, 13, 14] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb7 : b 7 → b 8 ∨ b 14 ∨ b 15 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 7 h
    change w ∈ ([8, 14, 15] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb8 : b 8 → b 0 ∨ b 15 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 8 h
    change w ∈ ([0, 15] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb9 : b 9 → b 10 ∨ b 16 ∨ b 17 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 9 h
    change w ∈ ([10, 16, 17] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb10 : b 10 → b 11 ∨ b 17 ∨ b 18 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 10 h
    change w ∈ ([11, 17, 18] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb11 : b 11 → b 12 ∨ b 18 ∨ b 19 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 11 h
    change w ∈ ([12, 18, 19] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb12 : b 12 → b 13 ∨ b 19 ∨ b 20 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 12 h
    change w ∈ ([13, 19, 20] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb13 : b 13 → b 14 ∨ b 20 ∨ b 21 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 13 h
    change w ∈ ([14, 20, 21] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb14 : b 14 → b 15 ∨ b 21 ∨ b 22 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 14 h
    change w ∈ ([15, 21, 22] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb15 : b 15 → b 0 ∨ b 22 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 15 h
    change w ∈ ([0, 22] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb16 : b 16 → b 1 ∨ b 17 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 16 h
    change w ∈ ([1, 17] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb17 : b 17 → b 1 ∨ b 18 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 17 h
    change w ∈ ([1, 18] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb18 : b 18 → b 1 ∨ b 19 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 18 h
    change w ∈ ([1, 19] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb19 : b 19 → b 1 ∨ b 20 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 19 h
    change w ∈ ([1, 20] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb20 : b 20 → b 1 ∨ b 21 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 20 h
    change w ∈ ([1, 21] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb21 : b 21 → b 1 ∨ b 22 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 21 h
    change w ∈ ([1, 22] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb22 : b 22 → b 0 ∨ b 1 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 22 h
    change w ∈ ([0, 1] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have h_a0 := ha0
  have h_b1 := hb0
  by_cases h_b0 : b 0
  · exact hd 0 h_a0 h_b0
  by_cases h_a1 : a 1
  · exact hd 1 h_a1 h_b1
  by_cases h_a16 : a 16
  · by_cases h_b16 : b 16
    · exact hd 16 h_a16 h_b16
    by_cases h_a17 : a 17
    rotate_left
    · rcases ca16 h_a16 with h | h <;> contradiction
    by_cases h_b17 : b 17
    · exact hd 17 h_a17 h_b17
    by_cases h_a18 : a 18
    rotate_left
    · rcases ca17 h_a17 with h | h <;> contradiction
    by_cases h_b18 : b 18
    · exact hd 18 h_a18 h_b18
    by_cases h_a19 : a 19
    rotate_left
    · rcases ca18 h_a18 with h | h <;> contradiction
    by_cases h_b19 : b 19
    · exact hd 19 h_a19 h_b19
    by_cases h_a20 : a 20
    rotate_left
    · rcases ca19 h_a19 with h | h <;> contradiction
    by_cases h_b20 : b 20
    · exact hd 20 h_a20 h_b20
    by_cases h_a21 : a 21
    rotate_left
    · rcases ca20 h_a20 with h | h <;> contradiction
    by_cases h_b21 : b 21
    · exact hd 21 h_a21 h_b21
    by_cases h_a22 : a 22
    rotate_left
    · rcases ca21 h_a21 with h | h <;> contradiction
    by_cases h_b22 : b 22
    · exact hd 22 h_a22 h_b22
    by_cases h_b8 : b 8
    · by_cases h_a8 : a 8
      · exact hd 8 h_a8 h_b8
      by_cases h_b15 : b 15
      rotate_left
      · rcases cb8 h_b8 with h | h <;> contradiction
      rcases cb15 h_b15 with h | h <;> contradiction
    · by_cases h_b2 : b 2
      · by_cases h_a2 : a 2
        · exact hd 2 h_a2 h_b2
        by_cases h_b9 : b 9
        · by_cases h_a9 : a 9
          · exact hd 9 h_a9 h_b9
          by_cases h_b10 : b 10
          rotate_left
          · rcases cb9 h_b9 with h | h | h <;> contradiction
          by_cases h_a10 : a 10
          · exact hd 10 h_a10 h_b10
          by_cases h_b11 : b 11
          rotate_left
          · rcases cb10 h_b10 with h | h | h <;> contradiction
          by_cases h_a11 : a 11
          · exact hd 11 h_a11 h_b11
          by_cases h_b12 : b 12
          rotate_left
          · rcases cb11 h_b11 with h | h | h <;> contradiction
          by_cases h_a12 : a 12
          · exact hd 12 h_a12 h_b12
          by_cases h_b13 : b 13
          rotate_left
          · rcases cb12 h_b12 with h | h | h <;> contradiction
          by_cases h_a13 : a 13
          · exact hd 13 h_a13 h_b13
          by_cases h_b14 : b 14
          rotate_left
          · rcases cb13 h_b13 with h | h | h <;> contradiction
          by_cases h_a14 : a 14
          · exact hd 14 h_a14 h_b14
          by_cases h_b15 : b 15
          rotate_left
          · rcases cb14 h_b14 with h | h | h <;> contradiction
          rcases cb15 h_b15 with h | h <;> contradiction
        · by_cases h_b10 : b 10
          · by_cases h_a10 : a 10
            · exact hd 10 h_a10 h_b10
            by_cases h_b11 : b 11
            rotate_left
            · rcases cb10 h_b10 with h | h | h <;> contradiction
            by_cases h_a11 : a 11
            · exact hd 11 h_a11 h_b11
            by_cases h_b12 : b 12
            rotate_left
            · rcases cb11 h_b11 with h | h | h <;> contradiction
            by_cases h_a12 : a 12
            · exact hd 12 h_a12 h_b12
            by_cases h_b13 : b 13
            rotate_left
            · rcases cb12 h_b12 with h | h | h <;> contradiction
            by_cases h_a13 : a 13
            · exact hd 13 h_a13 h_b13
            by_cases h_b14 : b 14
            rotate_left
            · rcases cb13 h_b13 with h | h | h <;> contradiction
            by_cases h_a14 : a 14
            · exact hd 14 h_a14 h_b14
            by_cases h_b15 : b 15
            rotate_left
            · rcases cb14 h_b14 with h | h | h <;> contradiction
            rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_b3 : b 3
            rotate_left
            · rcases cb2 h_b2 with h | h | h <;> contradiction
            by_cases h_a3 : a 3
            · exact hd 3 h_a3 h_b3
            by_cases h_b11 : b 11
            · by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_b12 : b 12
              rotate_left
              · rcases cb11 h_b11 with h | h | h <;> contradiction
              by_cases h_a12 : a 12
              · exact hd 12 h_a12 h_b12
              by_cases h_b13 : b 13
              rotate_left
              · rcases cb12 h_b12 with h | h | h <;> contradiction
              by_cases h_a13 : a 13
              · exact hd 13 h_a13 h_b13
              by_cases h_b14 : b 14
              rotate_left
              · rcases cb13 h_b13 with h | h | h <;> contradiction
              by_cases h_a14 : a 14
              · exact hd 14 h_a14 h_b14
              by_cases h_b15 : b 15
              rotate_left
              · rcases cb14 h_b14 with h | h | h <;> contradiction
              rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b4 : b 4
              rotate_left
              · rcases cb3 h_b3 with h | h | h <;> contradiction
              by_cases h_a4 : a 4
              · exact hd 4 h_a4 h_b4
              by_cases h_b12 : b 12
              · by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b5 : b 5
                rotate_left
                · rcases cb4 h_b4 with h | h | h <;> contradiction
                by_cases h_a5 : a 5
                · exact hd 5 h_a5 h_b5
                by_cases h_b13 : b 13
                · by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b6 : b 6
                  rotate_left
                  · rcases cb5 h_b5 with h | h | h <;> contradiction
                  by_cases h_a6 : a 6
                  · exact hd 6 h_a6 h_b6
                  by_cases h_b14 : b 14
                  · by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb6 h_b6 with h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb7 h_b7 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
      · by_cases h_b3 : b 3
        · by_cases h_a3 : a 3
          · exact hd 3 h_a3 h_b3
          by_cases h_b10 : b 10
          · by_cases h_a10 : a 10
            · exact hd 10 h_a10 h_b10
            by_cases h_b11 : b 11
            rotate_left
            · rcases cb10 h_b10 with h | h | h <;> contradiction
            by_cases h_a11 : a 11
            · exact hd 11 h_a11 h_b11
            by_cases h_b12 : b 12
            rotate_left
            · rcases cb11 h_b11 with h | h | h <;> contradiction
            by_cases h_a12 : a 12
            · exact hd 12 h_a12 h_b12
            by_cases h_b13 : b 13
            rotate_left
            · rcases cb12 h_b12 with h | h | h <;> contradiction
            by_cases h_a13 : a 13
            · exact hd 13 h_a13 h_b13
            by_cases h_b14 : b 14
            rotate_left
            · rcases cb13 h_b13 with h | h | h <;> contradiction
            by_cases h_a14 : a 14
            · exact hd 14 h_a14 h_b14
            by_cases h_b15 : b 15
            rotate_left
            · rcases cb14 h_b14 with h | h | h <;> contradiction
            rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_b11 : b 11
            · by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_b12 : b 12
              rotate_left
              · rcases cb11 h_b11 with h | h | h <;> contradiction
              by_cases h_a12 : a 12
              · exact hd 12 h_a12 h_b12
              by_cases h_b13 : b 13
              rotate_left
              · rcases cb12 h_b12 with h | h | h <;> contradiction
              by_cases h_a13 : a 13
              · exact hd 13 h_a13 h_b13
              by_cases h_b14 : b 14
              rotate_left
              · rcases cb13 h_b13 with h | h | h <;> contradiction
              by_cases h_a14 : a 14
              · exact hd 14 h_a14 h_b14
              by_cases h_b15 : b 15
              rotate_left
              · rcases cb14 h_b14 with h | h | h <;> contradiction
              rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b4 : b 4
              rotate_left
              · rcases cb3 h_b3 with h | h | h <;> contradiction
              by_cases h_a4 : a 4
              · exact hd 4 h_a4 h_b4
              by_cases h_b12 : b 12
              · by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b5 : b 5
                rotate_left
                · rcases cb4 h_b4 with h | h | h <;> contradiction
                by_cases h_a5 : a 5
                · exact hd 5 h_a5 h_b5
                by_cases h_b13 : b 13
                · by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b6 : b 6
                  rotate_left
                  · rcases cb5 h_b5 with h | h | h <;> contradiction
                  by_cases h_a6 : a 6
                  · exact hd 6 h_a6 h_b6
                  by_cases h_b14 : b 14
                  · by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb6 h_b6 with h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb7 h_b7 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
        · by_cases h_b4 : b 4
          · by_cases h_a4 : a 4
            · exact hd 4 h_a4 h_b4
            by_cases h_b11 : b 11
            · by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_b12 : b 12
              rotate_left
              · rcases cb11 h_b11 with h | h | h <;> contradiction
              by_cases h_a12 : a 12
              · exact hd 12 h_a12 h_b12
              by_cases h_b13 : b 13
              rotate_left
              · rcases cb12 h_b12 with h | h | h <;> contradiction
              by_cases h_a13 : a 13
              · exact hd 13 h_a13 h_b13
              by_cases h_b14 : b 14
              rotate_left
              · rcases cb13 h_b13 with h | h | h <;> contradiction
              by_cases h_a14 : a 14
              · exact hd 14 h_a14 h_b14
              by_cases h_b15 : b 15
              rotate_left
              · rcases cb14 h_b14 with h | h | h <;> contradiction
              rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b12 : b 12
              · by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b5 : b 5
                rotate_left
                · rcases cb4 h_b4 with h | h | h <;> contradiction
                by_cases h_a5 : a 5
                · exact hd 5 h_a5 h_b5
                by_cases h_b13 : b 13
                · by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b6 : b 6
                  rotate_left
                  · rcases cb5 h_b5 with h | h | h <;> contradiction
                  by_cases h_a6 : a 6
                  · exact hd 6 h_a6 h_b6
                  by_cases h_b14 : b 14
                  · by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb6 h_b6 with h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb7 h_b7 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_b5 : b 5
            · by_cases h_a5 : a 5
              · exact hd 5 h_a5 h_b5
              by_cases h_b12 : b 12
              · by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b13 : b 13
                · by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b6 : b 6
                  rotate_left
                  · rcases cb5 h_b5 with h | h | h <;> contradiction
                  by_cases h_a6 : a 6
                  · exact hd 6 h_a6 h_b6
                  by_cases h_b14 : b 14
                  · by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb6 h_b6 with h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb7 h_b7 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b6 : b 6
              · by_cases h_a6 : a 6
                · exact hd 6 h_a6 h_b6
                by_cases h_b13 : b 13
                · by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b14 : b 14
                  · by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb6 h_b6 with h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb7 h_b7 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b7 : b 7
                rotate_left
                · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                by_cases h_a7 : a 7
                · exact hd 7 h_a7 h_b7
                by_cases h_b14 : b 14
                · by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb7 h_b7 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
  · by_cases h_a2 : a 2
    · by_cases h_b2 : b 2
      · exact hd 2 h_a2 h_b2
      by_cases h_b8 : b 8
      · by_cases h_a8 : a 8
        · exact hd 8 h_a8 h_b8
        by_cases h_b15 : b 15
        rotate_left
        · rcases cb8 h_b8 with h | h <;> contradiction
        by_cases h_a15 : a 15
        · exact hd 15 h_a15 h_b15
        by_cases h_b22 : b 22
        rotate_left
        · rcases cb15 h_b15 with h | h <;> contradiction
        by_cases h_a22 : a 22
        · exact hd 22 h_a22 h_b22
        by_cases h_a3 : a 3
        · by_cases h_b3 : b 3
          · exact hd 3 h_a3 h_b3
          by_cases h_a4 : a 4
          · by_cases h_b4 : b 4
            · exact hd 4 h_a4 h_b4
            by_cases h_a5 : a 5
            · by_cases h_b5 : b 5
              · exact hd 5 h_a5 h_b5
              by_cases h_a6 : a 6
              · by_cases h_b6 : b 6
                · exact hd 6 h_a6 h_b6
                by_cases h_a7 : a 7
                · by_cases h_b7 : b 7
                  · exact hd 7 h_a7 h_b7
                  by_cases h_a14 : a 14
                  rotate_left
                  · rcases ca7 h_a7 with h | h | h <;> contradiction
                  by_cases h_b14 : b 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a14 : a 14
                  · by_cases h_b14 : b 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca14 h_a14 with h | h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a13 : a 13
                    rotate_left
                    · rcases ca6 h_a6 with h | h | h <;> contradiction
                    by_cases h_b13 : b 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_a20 : a 20
                    · by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca13 h_a13 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a12 : a 12
                · by_cases h_b12 : b 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_a19 : a 19
                  · by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a20 : a 20
                    · by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a13 : a 13
                      rotate_left
                      · rcases ca12 h_a12 with h | h | h <;> contradiction
                      by_cases h_b13 : b 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_a14 : a 14
                      · by_cases h_b14 : b 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca14 h_a14 with h | h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca13 h_a13 with h | h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a13 : a 13
                  rotate_left
                  · rcases ca5 h_a5 with h | h | h <;> contradiction
                  by_cases h_b13 : b 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_a14 : a 14
                  · by_cases h_b14 : b 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca14 h_a14 with h | h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a20 : a 20
                    · by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca13 h_a13 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
            · by_cases h_a11 : a 11
              · by_cases h_b11 : b 11
                · exact hd 11 h_a11 h_b11
                by_cases h_a18 : a 18
                · by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a19 : a 19
                  · by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a12 : a 12
                    rotate_left
                    · rcases ca11 h_a11 with h | h | h <;> contradiction
                    by_cases h_b12 : b 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_a20 : a 20
                    · by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a13 : a 13
                      rotate_left
                      · rcases ca12 h_a12 with h | h | h <;> contradiction
                      by_cases h_b13 : b 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_a14 : a 14
                      · by_cases h_b14 : b 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca14 h_a14 with h | h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca13 h_a13 with h | h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a12 : a 12
                rotate_left
                · rcases ca4 h_a4 with h | h | h <;> contradiction
                by_cases h_b12 : b 12
                · exact hd 12 h_a12 h_b12
                by_cases h_a19 : a 19
                · by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a20 : a 20
                  · by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a13 : a 13
                    rotate_left
                    · rcases ca12 h_a12 with h | h | h <;> contradiction
                    by_cases h_b13 : b 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_a14 : a 14
                    · by_cases h_b14 : b 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca14 h_a14 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca13 h_a13 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
          · by_cases h_a10 : a 10
            · by_cases h_b10 : b 10
              · exact hd 10 h_a10 h_b10
              by_cases h_a17 : a 17
              · by_cases h_b17 : b 17
                · exact hd 17 h_a17 h_b17
                by_cases h_a18 : a 18
                rotate_left
                · rcases ca17 h_a17 with h | h <;> contradiction
                by_cases h_b18 : b 18
                · exact hd 18 h_a18 h_b18
                by_cases h_a19 : a 19
                rotate_left
                · rcases ca18 h_a18 with h | h <;> contradiction
                by_cases h_b19 : b 19
                · exact hd 19 h_a19 h_b19
                by_cases h_a20 : a 20
                rotate_left
                · rcases ca19 h_a19 with h | h <;> contradiction
                by_cases h_b20 : b 20
                · exact hd 20 h_a20 h_b20
                by_cases h_a21 : a 21
                rotate_left
                · rcases ca20 h_a20 with h | h <;> contradiction
                rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a18 : a 18
                · by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a11 : a 11
                  rotate_left
                  · rcases ca10 h_a10 with h | h | h <;> contradiction
                  by_cases h_b11 : b 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_a19 : a 19
                  · by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a12 : a 12
                    rotate_left
                    · rcases ca11 h_a11 with h | h | h <;> contradiction
                    by_cases h_b12 : b 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_a20 : a 20
                    · by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a13 : a 13
                      rotate_left
                      · rcases ca12 h_a12 with h | h | h <;> contradiction
                      by_cases h_b13 : b 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_a14 : a 14
                      · by_cases h_b14 : b 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca14 h_a14 with h | h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca13 h_a13 with h | h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
            · by_cases h_a11 : a 11
              rotate_left
              · rcases ca3 h_a3 with h | h | h <;> contradiction
              by_cases h_b11 : b 11
              · exact hd 11 h_a11 h_b11
              by_cases h_a18 : a 18
              · by_cases h_b18 : b 18
                · exact hd 18 h_a18 h_b18
                by_cases h_a19 : a 19
                rotate_left
                · rcases ca18 h_a18 with h | h <;> contradiction
                by_cases h_b19 : b 19
                · exact hd 19 h_a19 h_b19
                by_cases h_a20 : a 20
                rotate_left
                · rcases ca19 h_a19 with h | h <;> contradiction
                by_cases h_b20 : b 20
                · exact hd 20 h_a20 h_b20
                by_cases h_a21 : a 21
                rotate_left
                · rcases ca20 h_a20 with h | h <;> contradiction
                rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a19 : a 19
                · by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a12 : a 12
                  rotate_left
                  · rcases ca11 h_a11 with h | h | h <;> contradiction
                  by_cases h_b12 : b 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_a20 : a 20
                  · by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a13 : a 13
                    rotate_left
                    · rcases ca12 h_a12 with h | h | h <;> contradiction
                    by_cases h_b13 : b 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_a14 : a 14
                    · by_cases h_b14 : b 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca14 h_a14 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca13 h_a13 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
        · by_cases h_a10 : a 10
          · by_cases h_b10 : b 10
            · exact hd 10 h_a10 h_b10
            by_cases h_a17 : a 17
            · by_cases h_b17 : b 17
              · exact hd 17 h_a17 h_b17
              by_cases h_a18 : a 18
              rotate_left
              · rcases ca17 h_a17 with h | h <;> contradiction
              by_cases h_b18 : b 18
              · exact hd 18 h_a18 h_b18
              by_cases h_a19 : a 19
              rotate_left
              · rcases ca18 h_a18 with h | h <;> contradiction
              by_cases h_b19 : b 19
              · exact hd 19 h_a19 h_b19
              by_cases h_a20 : a 20
              rotate_left
              · rcases ca19 h_a19 with h | h <;> contradiction
              by_cases h_b20 : b 20
              · exact hd 20 h_a20 h_b20
              by_cases h_a21 : a 21
              rotate_left
              · rcases ca20 h_a20 with h | h <;> contradiction
              rcases ca21 h_a21 with h | h <;> contradiction
            · by_cases h_a18 : a 18
              · by_cases h_b18 : b 18
                · exact hd 18 h_a18 h_b18
                by_cases h_a19 : a 19
                rotate_left
                · rcases ca18 h_a18 with h | h <;> contradiction
                by_cases h_b19 : b 19
                · exact hd 19 h_a19 h_b19
                by_cases h_a20 : a 20
                rotate_left
                · rcases ca19 h_a19 with h | h <;> contradiction
                by_cases h_b20 : b 20
                · exact hd 20 h_a20 h_b20
                by_cases h_a21 : a 21
                rotate_left
                · rcases ca20 h_a20 with h | h <;> contradiction
                rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a11 : a 11
                rotate_left
                · rcases ca10 h_a10 with h | h | h <;> contradiction
                by_cases h_b11 : b 11
                · exact hd 11 h_a11 h_b11
                by_cases h_a19 : a 19
                · by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a12 : a 12
                  rotate_left
                  · rcases ca11 h_a11 with h | h | h <;> contradiction
                  by_cases h_b12 : b 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_a20 : a 20
                  · by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a13 : a 13
                    rotate_left
                    · rcases ca12 h_a12 with h | h | h <;> contradiction
                    by_cases h_b13 : b 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_a14 : a 14
                    · by_cases h_b14 : b 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca14 h_a14 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca13 h_a13 with h | h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
          · by_cases h_a9 : a 9
            rotate_left
            · rcases ca2 h_a2 with h | h | h <;> contradiction
            by_cases h_b9 : b 9
            · exact hd 9 h_a9 h_b9
            by_cases h_a17 : a 17
            rotate_left
            · rcases ca9 h_a9 with h | h | h <;> contradiction
            by_cases h_b17 : b 17
            · exact hd 17 h_a17 h_b17
            by_cases h_a18 : a 18
            rotate_left
            · rcases ca17 h_a17 with h | h <;> contradiction
            by_cases h_b18 : b 18
            · exact hd 18 h_a18 h_b18
            by_cases h_a19 : a 19
            rotate_left
            · rcases ca18 h_a18 with h | h <;> contradiction
            by_cases h_b19 : b 19
            · exact hd 19 h_a19 h_b19
            by_cases h_a20 : a 20
            rotate_left
            · rcases ca19 h_a19 with h | h <;> contradiction
            by_cases h_b20 : b 20
            · exact hd 20 h_a20 h_b20
            by_cases h_a21 : a 21
            rotate_left
            · rcases ca20 h_a20 with h | h <;> contradiction
            rcases ca21 h_a21 with h | h <;> contradiction
      · by_cases h_b3 : b 3
        · by_cases h_a3 : a 3
          · exact hd 3 h_a3 h_b3
          by_cases h_b10 : b 10
          · by_cases h_a10 : a 10
            · exact hd 10 h_a10 h_b10
            by_cases h_a9 : a 9
            rotate_left
            · rcases ca2 h_a2 with h | h | h <;> contradiction
            by_cases h_b9 : b 9
            · exact hd 9 h_a9 h_b9
            by_cases h_a17 : a 17
            rotate_left
            · rcases ca9 h_a9 with h | h | h <;> contradiction
            by_cases h_b17 : b 17
            · exact hd 17 h_a17 h_b17
            by_cases h_a18 : a 18
            rotate_left
            · rcases ca17 h_a17 with h | h <;> contradiction
            by_cases h_b18 : b 18
            · exact hd 18 h_a18 h_b18
            by_cases h_b11 : b 11
            rotate_left
            · rcases cb10 h_b10 with h | h | h <;> contradiction
            by_cases h_a11 : a 11
            · exact hd 11 h_a11 h_b11
            by_cases h_a19 : a 19
            rotate_left
            · rcases ca18 h_a18 with h | h <;> contradiction
            by_cases h_b19 : b 19
            · exact hd 19 h_a19 h_b19
            by_cases h_b12 : b 12
            rotate_left
            · rcases cb11 h_b11 with h | h | h <;> contradiction
            by_cases h_a12 : a 12
            · exact hd 12 h_a12 h_b12
            by_cases h_a20 : a 20
            rotate_left
            · rcases ca19 h_a19 with h | h <;> contradiction
            by_cases h_b20 : b 20
            · exact hd 20 h_a20 h_b20
            by_cases h_b13 : b 13
            rotate_left
            · rcases cb12 h_b12 with h | h | h <;> contradiction
            by_cases h_a13 : a 13
            · exact hd 13 h_a13 h_b13
            by_cases h_a21 : a 21
            rotate_left
            · rcases ca20 h_a20 with h | h <;> contradiction
            by_cases h_b21 : b 21
            · exact hd 21 h_a21 h_b21
            by_cases h_b14 : b 14
            rotate_left
            · rcases cb13 h_b13 with h | h | h <;> contradiction
            by_cases h_a14 : a 14
            · exact hd 14 h_a14 h_b14
            by_cases h_a22 : a 22
            rotate_left
            · rcases ca21 h_a21 with h | h <;> contradiction
            by_cases h_b22 : b 22
            · exact hd 22 h_a22 h_b22
            by_cases h_b15 : b 15
            rotate_left
            · rcases cb14 h_b14 with h | h | h <;> contradiction
            rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_a10 : a 10
            · by_cases h_a17 : a 17
              · by_cases h_b17 : b 17
                · exact hd 17 h_a17 h_b17
                by_cases h_a18 : a 18
                rotate_left
                · rcases ca17 h_a17 with h | h <;> contradiction
                by_cases h_b18 : b 18
                · exact hd 18 h_a18 h_b18
                by_cases h_a19 : a 19
                rotate_left
                · rcases ca18 h_a18 with h | h <;> contradiction
                by_cases h_b19 : b 19
                · exact hd 19 h_a19 h_b19
                by_cases h_a20 : a 20
                rotate_left
                · rcases ca19 h_a19 with h | h <;> contradiction
                by_cases h_b20 : b 20
                · exact hd 20 h_a20 h_b20
                by_cases h_a21 : a 21
                rotate_left
                · rcases ca20 h_a20 with h | h <;> contradiction
                by_cases h_b21 : b 21
                · exact hd 21 h_a21 h_b21
                by_cases h_a22 : a 22
                rotate_left
                · rcases ca21 h_a21 with h | h <;> contradiction
                by_cases h_b22 : b 22
                · exact hd 22 h_a22 h_b22
                by_cases h_b11 : b 11
                · by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_b12 : b 12
                  rotate_left
                  · rcases cb11 h_b11 with h | h | h <;> contradiction
                  by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b4 : b 4
                  rotate_left
                  · rcases cb3 h_b3 with h | h | h <;> contradiction
                  by_cases h_a4 : a 4
                  · exact hd 4 h_a4 h_b4
                  by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b11 : b 11
                · by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_a18 : a 18
                  rotate_left
                  · rcases ca10 h_a10 with h | h | h <;> contradiction
                  by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_b12 : b 12
                  rotate_left
                  · rcases cb11 h_b11 with h | h | h <;> contradiction
                  by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  by_cases h_b21 : b 21
                  · exact hd 21 h_a21 h_b21
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_a22 : a 22
                  rotate_left
                  · rcases ca21 h_a21 with h | h <;> contradiction
                  by_cases h_b22 : b 22
                  · exact hd 22 h_a22 h_b22
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b4 : b 4
                  rotate_left
                  · rcases cb3 h_b3 with h | h | h <;> contradiction
                  by_cases h_a4 : a 4
                  · exact hd 4 h_a4 h_b4
                  by_cases h_a18 : a 18
                  · by_cases h_b18 : b 18
                    · exact hd 18 h_a18 h_b18
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca18 h_a18 with h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_a11 : a 11
                    rotate_left
                    · rcases ca10 h_a10 with h | h | h <;> contradiction
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca11 h_a11 with h | h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_a19 : a 19
                      · by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a12 : a 12
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca12 h_a12 with h | h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            by_cases h_a15 : a 15
                            · exact hd 15 h_a15 h_b15
                            by_cases h_b22 : b 22
                            rotate_left
                            · rcases cb15 h_b15 with h | h <;> contradiction
                            by_cases h_a22 : a 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a14 : a 14
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
            · by_cases h_a9 : a 9
              rotate_left
              · rcases ca2 h_a2 with h | h | h <;> contradiction
              by_cases h_b9 : b 9
              · exact hd 9 h_a9 h_b9
              by_cases h_a17 : a 17
              rotate_left
              · rcases ca9 h_a9 with h | h | h <;> contradiction
              by_cases h_b17 : b 17
              · exact hd 17 h_a17 h_b17
              by_cases h_a18 : a 18
              rotate_left
              · rcases ca17 h_a17 with h | h <;> contradiction
              by_cases h_b18 : b 18
              · exact hd 18 h_a18 h_b18
              by_cases h_a19 : a 19
              rotate_left
              · rcases ca18 h_a18 with h | h <;> contradiction
              by_cases h_b19 : b 19
              · exact hd 19 h_a19 h_b19
              by_cases h_a20 : a 20
              rotate_left
              · rcases ca19 h_a19 with h | h <;> contradiction
              by_cases h_b20 : b 20
              · exact hd 20 h_a20 h_b20
              by_cases h_a21 : a 21
              rotate_left
              · rcases ca20 h_a20 with h | h <;> contradiction
              by_cases h_b21 : b 21
              · exact hd 21 h_a21 h_b21
              by_cases h_a22 : a 22
              rotate_left
              · rcases ca21 h_a21 with h | h <;> contradiction
              by_cases h_b22 : b 22
              · exact hd 22 h_a22 h_b22
              by_cases h_b11 : b 11
              · by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                by_cases h_b12 : b 12
                rotate_left
                · rcases cb11 h_b11 with h | h | h <;> contradiction
                by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b4 : b 4
                rotate_left
                · rcases cb3 h_b3 with h | h | h <;> contradiction
                by_cases h_a4 : a 4
                · exact hd 4 h_a4 h_b4
                by_cases h_b12 : b 12
                · by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b5 : b 5
                  rotate_left
                  · rcases cb4 h_b4 with h | h | h <;> contradiction
                  by_cases h_a5 : a 5
                  · exact hd 5 h_a5 h_b5
                  by_cases h_b13 : b 13
                  · by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
        · by_cases h_b4 : b 4
          · by_cases h_a4 : a 4
            · exact hd 4 h_a4 h_b4
            by_cases h_a9 : a 9
            · by_cases h_b9 : b 9
              · exact hd 9 h_a9 h_b9
              by_cases h_a17 : a 17
              · by_cases h_b17 : b 17
                · exact hd 17 h_a17 h_b17
                by_cases h_a18 : a 18
                rotate_left
                · rcases ca17 h_a17 with h | h <;> contradiction
                by_cases h_b18 : b 18
                · exact hd 18 h_a18 h_b18
                by_cases h_a19 : a 19
                rotate_left
                · rcases ca18 h_a18 with h | h <;> contradiction
                by_cases h_b19 : b 19
                · exact hd 19 h_a19 h_b19
                by_cases h_a20 : a 20
                rotate_left
                · rcases ca19 h_a19 with h | h <;> contradiction
                by_cases h_b20 : b 20
                · exact hd 20 h_a20 h_b20
                by_cases h_a21 : a 21
                rotate_left
                · rcases ca20 h_a20 with h | h <;> contradiction
                by_cases h_b21 : b 21
                · exact hd 21 h_a21 h_b21
                by_cases h_a22 : a 22
                rotate_left
                · rcases ca21 h_a21 with h | h <;> contradiction
                by_cases h_b22 : b 22
                · exact hd 22 h_a22 h_b22
                by_cases h_b11 : b 11
                · by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_b12 : b 12
                  rotate_left
                  · rcases cb11 h_b11 with h | h | h <;> contradiction
                  by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h | h <;> contradiction
                by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_b11 : b 11
                · by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_a18 : a 18
                  rotate_left
                  · rcases ca10 h_a10 with h | h | h <;> contradiction
                  by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_b12 : b 12
                  rotate_left
                  · rcases cb11 h_b11 with h | h | h <;> contradiction
                  by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  by_cases h_b21 : b 21
                  · exact hd 21 h_a21 h_b21
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_a22 : a 22
                  rotate_left
                  · rcases ca21 h_a21 with h | h <;> contradiction
                  by_cases h_b22 : b 22
                  · exact hd 22 h_a22 h_b22
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_a18 : a 18
                  · by_cases h_b18 : b 18
                    · exact hd 18 h_a18 h_b18
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca18 h_a18 with h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_a11 : a 11
                    rotate_left
                    · rcases ca10 h_a10 with h | h | h <;> contradiction
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca11 h_a11 with h | h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_a19 : a 19
                      · by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a12 : a 12
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca12 h_a12 with h | h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            by_cases h_a15 : a 15
                            · exact hd 15 h_a15 h_b15
                            by_cases h_b22 : b 22
                            rotate_left
                            · rcases cb15 h_b15 with h | h <;> contradiction
                            by_cases h_a22 : a 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a14 : a 14
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
            · by_cases h_a10 : a 10
              · by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_a17 : a 17
                · by_cases h_b17 : b 17
                  · exact hd 17 h_a17 h_b17
                  by_cases h_a18 : a 18
                  rotate_left
                  · rcases ca17 h_a17 with h | h <;> contradiction
                  by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  by_cases h_b21 : b 21
                  · exact hd 21 h_a21 h_b21
                  by_cases h_a22 : a 22
                  rotate_left
                  · rcases ca21 h_a21 with h | h <;> contradiction
                  by_cases h_b22 : b 22
                  · exact hd 22 h_a22 h_b22
                  by_cases h_b11 : b 11
                  · by_cases h_a11 : a 11
                    · exact hd 11 h_a11 h_b11
                    by_cases h_b12 : b 12
                    rotate_left
                    · rcases cb11 h_b11 with h | h | h <;> contradiction
                    by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b11 : b 11
                  · by_cases h_a11 : a 11
                    · exact hd 11 h_a11 h_b11
                    by_cases h_a18 : a 18
                    rotate_left
                    · rcases ca10 h_a10 with h | h | h <;> contradiction
                    by_cases h_b18 : b 18
                    · exact hd 18 h_a18 h_b18
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca18 h_a18 with h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_b12 : b 12
                    rotate_left
                    · rcases cb11 h_b11 with h | h | h <;> contradiction
                    by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_a18 : a 18
                    · by_cases h_b18 : b 18
                      · exact hd 18 h_a18 h_b18
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca18 h_a18 with h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b5 : b 5
                        rotate_left
                        · rcases cb4 h_b4 with h | h | h <;> contradiction
                        by_cases h_a5 : a 5
                        · exact hd 5 h_a5 h_b5
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_a11 : a 11
                      rotate_left
                      · rcases ca10 h_a10 with h | h | h <;> contradiction
                      by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b5 : b 5
                        rotate_left
                        · rcases cb4 h_b4 with h | h | h <;> contradiction
                        by_cases h_a5 : a 5
                        · exact hd 5 h_a5 h_b5
                        by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb5 h_b5 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_a12 : a 12
                          rotate_left
                          · rcases ca11 h_a11 with h | h | h <;> contradiction
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb5 h_b5 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              by_cases h_a15 : a 15
                              · exact hd 15 h_a15 h_b15
                              by_cases h_b22 : b 22
                              rotate_left
                              · rcases cb15 h_b15 with h | h <;> contradiction
                              by_cases h_a22 : a 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a14 : a 14
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca13 h_a13 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a3 : a 3
                rotate_left
                · rcases ca2 h_a2 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                rotate_left
                · rcases ca3 h_a3 with h | h | h <;> contradiction
                by_cases h_b11 : b 11
                · exact hd 11 h_a11 h_b11
                by_cases h_a18 : a 18
                · by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  by_cases h_b21 : b 21
                  · exact hd 21 h_a21 h_b21
                  by_cases h_a22 : a 22
                  rotate_left
                  · rcases ca21 h_a21 with h | h <;> contradiction
                  by_cases h_b22 : b 22
                  · exact hd 22 h_a22 h_b22
                  by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca11 h_a11 with h | h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_a19 : a 19
                    · by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_a12 : a 12
                      rotate_left
                      · rcases ca11 h_a11 with h | h | h <;> contradiction
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca12 h_a12 with h | h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_a20 : a 20
                          · by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_a13 : a 13
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca13 h_a13 with h | h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          by_cases h_a15 : a 15
                          · exact hd 15 h_a15 h_b15
                          by_cases h_b22 : b 22
                          rotate_left
                          · rcases cb15 h_b15 with h | h <;> contradiction
                          by_cases h_a22 : a 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_a20 : a 20
                          · by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a13 : a 13
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca14 h_a14 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
          · by_cases h_b5 : b 5
            · by_cases h_a5 : a 5
              · exact hd 5 h_a5 h_b5
              by_cases h_a9 : a 9
              · by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a17 : a 17
                · by_cases h_b17 : b 17
                  · exact hd 17 h_a17 h_b17
                  by_cases h_a18 : a 18
                  rotate_left
                  · rcases ca17 h_a17 with h | h <;> contradiction
                  by_cases h_b18 : b 18
                  · exact hd 18 h_a18 h_b18
                  by_cases h_a19 : a 19
                  rotate_left
                  · rcases ca18 h_a18 with h | h <;> contradiction
                  by_cases h_b19 : b 19
                  · exact hd 19 h_a19 h_b19
                  by_cases h_a20 : a 20
                  rotate_left
                  · rcases ca19 h_a19 with h | h <;> contradiction
                  by_cases h_b20 : b 20
                  · exact hd 20 h_a20 h_b20
                  by_cases h_a21 : a 21
                  rotate_left
                  · rcases ca20 h_a20 with h | h <;> contradiction
                  by_cases h_b21 : b 21
                  · exact hd 21 h_a21 h_b21
                  by_cases h_a22 : a 22
                  rotate_left
                  · rcases ca21 h_a21 with h | h <;> contradiction
                  by_cases h_b22 : b 22
                  · exact hd 22 h_a22 h_b22
                  by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h | h <;> contradiction
                  by_cases h_b10 : b 10
                  · exact hd 10 h_a10 h_b10
                  by_cases h_a18 : a 18
                  · by_cases h_b18 : b 18
                    · exact hd 18 h_a18 h_b18
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca18 h_a18 with h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_a11 : a 11
                    rotate_left
                    · rcases ca10 h_a10 with h | h | h <;> contradiction
                    by_cases h_b11 : b 11
                    · exact hd 11 h_a11 h_b11
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca11 h_a11 with h | h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_a19 : a 19
                      · by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a12 : a 12
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca12 h_a12 with h | h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            by_cases h_a15 : a 15
                            · exact hd 15 h_a15 h_b15
                            by_cases h_b22 : b 22
                            rotate_left
                            · rcases cb15 h_b15 with h | h <;> contradiction
                            by_cases h_a22 : a 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a14 : a 14
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
              · by_cases h_a10 : a 10
                · by_cases h_b10 : b 10
                  · exact hd 10 h_a10 h_b10
                  by_cases h_a17 : a 17
                  · by_cases h_b17 : b 17
                    · exact hd 17 h_a17 h_b17
                    by_cases h_a18 : a 18
                    rotate_left
                    · rcases ca17 h_a17 with h | h <;> contradiction
                    by_cases h_b18 : b 18
                    · exact hd 18 h_a18 h_b18
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca18 h_a18 with h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_a18 : a 18
                    · by_cases h_b18 : b 18
                      · exact hd 18 h_a18 h_b18
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca18 h_a18 with h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_a11 : a 11
                      rotate_left
                      · rcases ca10 h_a10 with h | h | h <;> contradiction
                      by_cases h_b11 : b 11
                      · exact hd 11 h_a11 h_b11
                      by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb5 h_b5 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_a12 : a 12
                          rotate_left
                          · rcases ca11 h_a11 with h | h | h <;> contradiction
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb5 h_b5 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              by_cases h_a15 : a 15
                              · exact hd 15 h_a15 h_b15
                              by_cases h_b22 : b 22
                              rotate_left
                              · rcases cb15 h_b15 with h | h <;> contradiction
                              by_cases h_a22 : a 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a14 : a 14
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca13 h_a13 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a3 : a 3
                  rotate_left
                  · rcases ca2 h_a2 with h | h | h <;> contradiction
                  by_cases h_a11 : a 11
                  · by_cases h_b11 : b 11
                    · exact hd 11 h_a11 h_b11
                    by_cases h_a18 : a 18
                    · by_cases h_b18 : b 18
                      · exact hd 18 h_a18 h_b18
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca18 h_a18 with h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb5 h_b5 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_a12 : a 12
                          rotate_left
                          · rcases ca11 h_a11 with h | h | h <;> contradiction
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb5 h_b5 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              by_cases h_a15 : a 15
                              · exact hd 15 h_a15 h_b15
                              by_cases h_b22 : b 22
                              rotate_left
                              · rcases cb15 h_b15 with h | h <;> contradiction
                              by_cases h_a22 : a 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a14 : a 14
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca13 h_a13 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a4 : a 4
                    rotate_left
                    · rcases ca3 h_a3 with h | h | h <;> contradiction
                    by_cases h_a12 : a 12
                    rotate_left
                    · rcases ca4 h_a4 with h | h | h <;> contradiction
                    by_cases h_b12 : b 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_a19 : a 19
                    · by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca12 h_a12 with h | h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_a20 : a 20
                          · by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_a13 : a 13
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca13 h_a13 with h | h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          by_cases h_a15 : a 15
                          · exact hd 15 h_a15 h_b15
                          by_cases h_b22 : b 22
                          rotate_left
                          · rcases cb15 h_b15 with h | h <;> contradiction
                          by_cases h_a22 : a 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_a20 : a 20
                          · by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a13 : a 13
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca14 h_a14 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
            · by_cases h_b6 : b 6
              · by_cases h_a6 : a 6
                · exact hd 6 h_a6 h_b6
                by_cases h_a9 : a 9
                · by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a17 : a 17
                  · by_cases h_b17 : b 17
                    · exact hd 17 h_a17 h_b17
                    by_cases h_a18 : a 18
                    rotate_left
                    · rcases ca17 h_a17 with h | h <;> contradiction
                    by_cases h_b18 : b 18
                    · exact hd 18 h_a18 h_b18
                    by_cases h_a19 : a 19
                    rotate_left
                    · rcases ca18 h_a18 with h | h <;> contradiction
                    by_cases h_b19 : b 19
                    · exact hd 19 h_a19 h_b19
                    by_cases h_a20 : a 20
                    rotate_left
                    · rcases ca19 h_a19 with h | h <;> contradiction
                    by_cases h_b20 : b 20
                    · exact hd 20 h_a20 h_b20
                    by_cases h_a21 : a 21
                    rotate_left
                    · rcases ca20 h_a20 with h | h <;> contradiction
                    by_cases h_b21 : b 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca21 h_a21 with h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_a10 : a 10
                    rotate_left
                    · rcases ca9 h_a9 with h | h | h <;> contradiction
                    by_cases h_b10 : b 10
                    · exact hd 10 h_a10 h_b10
                    by_cases h_a18 : a 18
                    · by_cases h_b18 : b 18
                      · exact hd 18 h_a18 h_b18
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca18 h_a18 with h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_a11 : a 11
                      rotate_left
                      · rcases ca10 h_a10 with h | h | h <;> contradiction
                      by_cases h_b11 : b 11
                      · exact hd 11 h_a11 h_b11
                      by_cases h_a19 : a 19
                      · by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a12 : a 12
                        rotate_left
                        · rcases ca11 h_a11 with h | h | h <;> contradiction
                        by_cases h_b12 : b 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca12 h_a12 with h | h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              by_cases h_b21 : b 21
                              · exact hd 21 h_a21 h_b21
                              by_cases h_a22 : a 22
                              rotate_left
                              · rcases ca21 h_a21 with h | h <;> contradiction
                              by_cases h_b22 : b 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            by_cases h_a15 : a 15
                            · exact hd 15 h_a15 h_b15
                            by_cases h_b22 : b 22
                            rotate_left
                            · rcases cb15 h_b15 with h | h <;> contradiction
                            by_cases h_a22 : a 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_a14 : a 14
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_a10 : a 10
                  · by_cases h_b10 : b 10
                    · exact hd 10 h_a10 h_b10
                    by_cases h_a17 : a 17
                    · by_cases h_b17 : b 17
                      · exact hd 17 h_a17 h_b17
                      by_cases h_a18 : a 18
                      rotate_left
                      · rcases ca17 h_a17 with h | h <;> contradiction
                      by_cases h_b18 : b 18
                      · exact hd 18 h_a18 h_b18
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca18 h_a18 with h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      by_cases h_b21 : b 21
                      · exact hd 21 h_a21 h_b21
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca21 h_a21 with h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_a18 : a 18
                      · by_cases h_b18 : b 18
                        · exact hd 18 h_a18 h_b18
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca18 h_a18 with h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a11 : a 11
                        rotate_left
                        · rcases ca10 h_a10 with h | h | h <;> contradiction
                        by_cases h_b11 : b 11
                        · exact hd 11 h_a11 h_b11
                        by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_a12 : a 12
                          rotate_left
                          · rcases ca11 h_a11 with h | h | h <;> contradiction
                          by_cases h_b12 : b 12
                          · exact hd 12 h_a12 h_b12
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              by_cases h_a15 : a 15
                              · exact hd 15 h_a15 h_b15
                              by_cases h_b22 : b 22
                              rotate_left
                              · rcases cb15 h_b15 with h | h <;> contradiction
                              by_cases h_a22 : a 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a14 : a 14
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca13 h_a13 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a3 : a 3
                    rotate_left
                    · rcases ca2 h_a2 with h | h | h <;> contradiction
                    by_cases h_a11 : a 11
                    · by_cases h_b11 : b 11
                      · exact hd 11 h_a11 h_b11
                      by_cases h_a18 : a 18
                      · by_cases h_b18 : b 18
                        · exact hd 18 h_a18 h_b18
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca18 h_a18 with h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        by_cases h_b21 : b 21
                        · exact hd 21 h_a21 h_b21
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca21 h_a21 with h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_a12 : a 12
                          rotate_left
                          · rcases ca11 h_a11 with h | h | h <;> contradiction
                          by_cases h_b12 : b 12
                          · exact hd 12 h_a12 h_b12
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              by_cases h_a15 : a 15
                              · exact hd 15 h_a15 h_b15
                              by_cases h_b22 : b 22
                              rotate_left
                              · rcases cb15 h_b15 with h | h <;> contradiction
                              by_cases h_a22 : a 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a14 : a 14
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca13 h_a13 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a4 : a 4
                      rotate_left
                      · rcases ca3 h_a3 with h | h | h <;> contradiction
                      by_cases h_a12 : a 12
                      · by_cases h_b12 : b 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          by_cases h_b21 : b 21
                          · exact hd 21 h_a21 h_b21
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca21 h_a21 with h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                by_cases h_b21 : b 21
                                · exact hd 21 h_a21 h_b21
                                by_cases h_a22 : a 22
                                rotate_left
                                · rcases ca21 h_a21 with h | h <;> contradiction
                                by_cases h_b22 : b 22
                                · exact hd 22 h_a22 h_b22
                                by_cases h_b15 : b 15
                                rotate_left
                                · rcases cb14 h_b14 with h | h | h <;> contradiction
                                rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              by_cases h_a15 : a 15
                              · exact hd 15 h_a15 h_b15
                              by_cases h_b22 : b 22
                              rotate_left
                              · rcases cb15 h_b15 with h | h <;> contradiction
                              by_cases h_a22 : a 22
                              · exact hd 22 h_a22 h_b22
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_a14 : a 14
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                                · by_cases h_a21 : a 21
                                  rotate_left
                                  · rcases ca13 h_a13 with h | h | h <;> contradiction
                                  rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a5 : a 5
                        rotate_left
                        · rcases ca4 h_a4 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        rotate_left
                        · rcases ca5 h_a5 with h | h | h <;> contradiction
                        by_cases h_b13 : b 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_a14 : a 14
                        · by_cases h_b14 : b 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          by_cases h_a15 : a 15
                          · exact hd 15 h_a15 h_b15
                          by_cases h_b22 : b 22
                          rotate_left
                          · rcases cb15 h_b15 with h | h <;> contradiction
                          by_cases h_a22 : a 22
                          · exact hd 22 h_a22 h_b22
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca14 h_a14 with h | h | h <;> contradiction
                          rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a21 : a 21
                          · by_cases h_b21 : b 21
                            · exact hd 21 h_a21 h_b21
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca21 h_a21 with h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            by_cases h_b14 : b 14
                            · by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca13 h_a13 with h | h | h <;> contradiction
                            rcases ca20 h_a20 with h | h <;> contradiction
              · by_cases h_b7 : b 7
                rotate_left
                · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                by_cases h_a7 : a 7
                · exact hd 7 h_a7 h_b7
                by_cases h_b15 : b 15
                · by_cases h_a15 : a 15
                  · exact hd 15 h_a15 h_b15
                  by_cases h_b22 : b 22
                  rotate_left
                  · rcases cb15 h_b15 with h | h <;> contradiction
                  by_cases h_a22 : a 22
                  · exact hd 22 h_a22 h_b22
                  by_cases h_a9 : a 9
                  · by_cases h_b9 : b 9
                    · exact hd 9 h_a9 h_b9
                    by_cases h_a17 : a 17
                    · by_cases h_b17 : b 17
                      · exact hd 17 h_a17 h_b17
                      by_cases h_a18 : a 18
                      rotate_left
                      · rcases ca17 h_a17 with h | h <;> contradiction
                      by_cases h_b18 : b 18
                      · exact hd 18 h_a18 h_b18
                      by_cases h_a19 : a 19
                      rotate_left
                      · rcases ca18 h_a18 with h | h <;> contradiction
                      by_cases h_b19 : b 19
                      · exact hd 19 h_a19 h_b19
                      by_cases h_a20 : a 20
                      rotate_left
                      · rcases ca19 h_a19 with h | h <;> contradiction
                      by_cases h_b20 : b 20
                      · exact hd 20 h_a20 h_b20
                      by_cases h_a21 : a 21
                      rotate_left
                      · rcases ca20 h_a20 with h | h <;> contradiction
                      rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a10 : a 10
                      rotate_left
                      · rcases ca9 h_a9 with h | h | h <;> contradiction
                      by_cases h_b10 : b 10
                      · exact hd 10 h_a10 h_b10
                      by_cases h_a18 : a 18
                      · by_cases h_b18 : b 18
                        · exact hd 18 h_a18 h_b18
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca18 h_a18 with h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a11 : a 11
                        rotate_left
                        · rcases ca10 h_a10 with h | h | h <;> contradiction
                        by_cases h_b11 : b 11
                        · exact hd 11 h_a11 h_b11
                        by_cases h_a19 : a 19
                        · by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a12 : a 12
                          rotate_left
                          · rcases ca11 h_a11 with h | h | h <;> contradiction
                          by_cases h_b12 : b 12
                          · exact hd 12 h_a12 h_b12
                          by_cases h_a20 : a 20
                          · by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a13 : a 13
                            rotate_left
                            · rcases ca12 h_a12 with h | h | h <;> contradiction
                            by_cases h_b13 : b 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a14 : a 14
                            · by_cases h_b14 : b 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca14 h_a14 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                  · by_cases h_a10 : a 10
                    · by_cases h_b10 : b 10
                      · exact hd 10 h_a10 h_b10
                      by_cases h_a17 : a 17
                      · by_cases h_b17 : b 17
                        · exact hd 17 h_a17 h_b17
                        by_cases h_a18 : a 18
                        rotate_left
                        · rcases ca17 h_a17 with h | h <;> contradiction
                        by_cases h_b18 : b 18
                        · exact hd 18 h_a18 h_b18
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca18 h_a18 with h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a18 : a 18
                        · by_cases h_b18 : b 18
                          · exact hd 18 h_a18 h_b18
                          by_cases h_a19 : a 19
                          rotate_left
                          · rcases ca18 h_a18 with h | h <;> contradiction
                          by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a11 : a 11
                          rotate_left
                          · rcases ca10 h_a10 with h | h | h <;> contradiction
                          by_cases h_b11 : b 11
                          · exact hd 11 h_a11 h_b11
                          by_cases h_a19 : a 19
                          · by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a12 : a 12
                            rotate_left
                            · rcases ca11 h_a11 with h | h | h <;> contradiction
                            by_cases h_b12 : b 12
                            · exact hd 12 h_a12 h_b12
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a14 : a 14
                              · by_cases h_b14 : b 14
                                · exact hd 14 h_a14 h_b14
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a3 : a 3
                      rotate_left
                      · rcases ca2 h_a2 with h | h | h <;> contradiction
                      by_cases h_a11 : a 11
                      · by_cases h_b11 : b 11
                        · exact hd 11 h_a11 h_b11
                        by_cases h_a18 : a 18
                        · by_cases h_b18 : b 18
                          · exact hd 18 h_a18 h_b18
                          by_cases h_a19 : a 19
                          rotate_left
                          · rcases ca18 h_a18 with h | h <;> contradiction
                          by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a19 : a 19
                          · by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a12 : a 12
                            rotate_left
                            · rcases ca11 h_a11 with h | h | h <;> contradiction
                            by_cases h_b12 : b 12
                            · exact hd 12 h_a12 h_b12
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a14 : a 14
                              · by_cases h_b14 : b 14
                                · exact hd 14 h_a14 h_b14
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a4 : a 4
                        rotate_left
                        · rcases ca3 h_a3 with h | h | h <;> contradiction
                        by_cases h_a12 : a 12
                        · by_cases h_b12 : b 12
                          · exact hd 12 h_a12 h_b12
                          by_cases h_a19 : a 19
                          · by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a14 : a 14
                              · by_cases h_b14 : b 14
                                · exact hd 14 h_a14 h_b14
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca14 h_a14 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a5 : a 5
                          rotate_left
                          · rcases ca4 h_a4 with h | h | h <;> contradiction
                          by_cases h_a13 : a 13
                          · by_cases h_b13 : b 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_a14 : a 14
                            · by_cases h_b14 : b 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca14 h_a14 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a6 : a 6
                            rotate_left
                            · rcases ca5 h_a5 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            rotate_left
                            · rcases ca6 h_a6 with h | h | h <;> contradiction
                            by_cases h_b14 : b 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca14 h_a14 with h | h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                · by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb7 h_b7 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b21 : b 21
                  · by_cases h_a21 : a 21
                    · exact hd 21 h_a21 h_b21
                    by_cases h_a9 : a 9
                    · by_cases h_b9 : b 9
                      · exact hd 9 h_a9 h_b9
                      by_cases h_a17 : a 17
                      · by_cases h_b17 : b 17
                        · exact hd 17 h_a17 h_b17
                        by_cases h_a18 : a 18
                        rotate_left
                        · rcases ca17 h_a17 with h | h <;> contradiction
                        by_cases h_b18 : b 18
                        · exact hd 18 h_a18 h_b18
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca18 h_a18 with h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        rcases ca20 h_a20 with h | h <;> contradiction
                      · by_cases h_a10 : a 10
                        rotate_left
                        · rcases ca9 h_a9 with h | h | h <;> contradiction
                        by_cases h_b10 : b 10
                        · exact hd 10 h_a10 h_b10
                        by_cases h_a18 : a 18
                        · by_cases h_b18 : b 18
                          · exact hd 18 h_a18 h_b18
                          by_cases h_a19 : a 19
                          rotate_left
                          · rcases ca18 h_a18 with h | h <;> contradiction
                          by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          rcases ca20 h_a20 with h | h <;> contradiction
                        · by_cases h_a11 : a 11
                          rotate_left
                          · rcases ca10 h_a10 with h | h | h <;> contradiction
                          by_cases h_b11 : b 11
                          · exact hd 11 h_a11 h_b11
                          by_cases h_a19 : a 19
                          · by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            rcases ca20 h_a20 with h | h <;> contradiction
                          · by_cases h_a12 : a 12
                            rotate_left
                            · rcases ca11 h_a11 with h | h | h <;> contradiction
                            by_cases h_b12 : b 12
                            · exact hd 12 h_a12 h_b12
                            by_cases h_a13 : a 13
                            · by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                            · by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                    · by_cases h_a10 : a 10
                      · by_cases h_b10 : b 10
                        · exact hd 10 h_a10 h_b10
                        by_cases h_a17 : a 17
                        · by_cases h_b17 : b 17
                          · exact hd 17 h_a17 h_b17
                          by_cases h_a18 : a 18
                          rotate_left
                          · rcases ca17 h_a17 with h | h <;> contradiction
                          by_cases h_b18 : b 18
                          · exact hd 18 h_a18 h_b18
                          by_cases h_a19 : a 19
                          rotate_left
                          · rcases ca18 h_a18 with h | h <;> contradiction
                          by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          rcases ca20 h_a20 with h | h <;> contradiction
                        · by_cases h_a18 : a 18
                          · by_cases h_b18 : b 18
                            · exact hd 18 h_a18 h_b18
                            by_cases h_a19 : a 19
                            rotate_left
                            · rcases ca18 h_a18 with h | h <;> contradiction
                            by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            rcases ca20 h_a20 with h | h <;> contradiction
                          · by_cases h_a11 : a 11
                            rotate_left
                            · rcases ca10 h_a10 with h | h | h <;> contradiction
                            by_cases h_b11 : b 11
                            · exact hd 11 h_a11 h_b11
                            by_cases h_a19 : a 19
                            · by_cases h_b19 : b 19
                              · exact hd 19 h_a19 h_b19
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca19 h_a19 with h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                            · by_cases h_a12 : a 12
                              rotate_left
                              · rcases ca11 h_a11 with h | h | h <;> contradiction
                              by_cases h_b12 : b 12
                              · exact hd 12 h_a12 h_b12
                              by_cases h_a13 : a 13
                              · by_cases h_b13 : b 13
                                · exact hd 13 h_a13 h_b13
                                by_cases h_a20 : a 20
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca20 h_a20 with h | h <;> contradiction
                              · by_cases h_a20 : a 20
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                rcases ca20 h_a20 with h | h <;> contradiction
                      · by_cases h_a3 : a 3
                        rotate_left
                        · rcases ca2 h_a2 with h | h | h <;> contradiction
                        by_cases h_a11 : a 11
                        · by_cases h_b11 : b 11
                          · exact hd 11 h_a11 h_b11
                          by_cases h_a18 : a 18
                          · by_cases h_b18 : b 18
                            · exact hd 18 h_a18 h_b18
                            by_cases h_a19 : a 19
                            rotate_left
                            · rcases ca18 h_a18 with h | h <;> contradiction
                            by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            rcases ca20 h_a20 with h | h <;> contradiction
                          · by_cases h_a19 : a 19
                            · by_cases h_b19 : b 19
                              · exact hd 19 h_a19 h_b19
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca19 h_a19 with h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                            · by_cases h_a12 : a 12
                              rotate_left
                              · rcases ca11 h_a11 with h | h | h <;> contradiction
                              by_cases h_b12 : b 12
                              · exact hd 12 h_a12 h_b12
                              by_cases h_a13 : a 13
                              · by_cases h_b13 : b 13
                                · exact hd 13 h_a13 h_b13
                                by_cases h_a20 : a 20
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca20 h_a20 with h | h <;> contradiction
                              · by_cases h_a20 : a 20
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                rcases ca20 h_a20 with h | h <;> contradiction
                        · by_cases h_a4 : a 4
                          rotate_left
                          · rcases ca3 h_a3 with h | h | h <;> contradiction
                          by_cases h_a12 : a 12
                          · by_cases h_b12 : b 12
                            · exact hd 12 h_a12 h_b12
                            by_cases h_a13 : a 13
                            · by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                            · by_cases h_a19 : a 19
                              · by_cases h_b19 : b 19
                                · exact hd 19 h_a19 h_b19
                                by_cases h_a20 : a 20
                                rotate_left
                                · rcases ca19 h_a19 with h | h <;> contradiction
                                rcases ca20 h_a20 with h | h <;> contradiction
                              · by_cases h_a20 : a 20
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                rcases ca20 h_a20 with h | h <;> contradiction
                          · by_cases h_a5 : a 5
                            rotate_left
                            · rcases ca4 h_a4 with h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca6 h_a6 with h | h | h <;> contradiction
                              by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca5 h_a5 with h | h | h <;> contradiction
                              by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca20 h_a20 with h | h <;> contradiction
                  · by_cases h_b22 : b 22
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    by_cases h_a22 : a 22
                    · exact hd 22 h_a22 h_b22
                    by_cases h_a9 : a 9
                    · by_cases h_b9 : b 9
                      · exact hd 9 h_a9 h_b9
                      by_cases h_a17 : a 17
                      · by_cases h_b17 : b 17
                        · exact hd 17 h_a17 h_b17
                        by_cases h_a18 : a 18
                        rotate_left
                        · rcases ca17 h_a17 with h | h <;> contradiction
                        by_cases h_b18 : b 18
                        · exact hd 18 h_a18 h_b18
                        by_cases h_a19 : a 19
                        rotate_left
                        · rcases ca18 h_a18 with h | h <;> contradiction
                        by_cases h_b19 : b 19
                        · exact hd 19 h_a19 h_b19
                        by_cases h_a20 : a 20
                        rotate_left
                        · rcases ca19 h_a19 with h | h <;> contradiction
                        by_cases h_b20 : b 20
                        · exact hd 20 h_a20 h_b20
                        by_cases h_a21 : a 21
                        rotate_left
                        · rcases ca20 h_a20 with h | h <;> contradiction
                        rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a10 : a 10
                        rotate_left
                        · rcases ca9 h_a9 with h | h | h <;> contradiction
                        by_cases h_b10 : b 10
                        · exact hd 10 h_a10 h_b10
                        by_cases h_a18 : a 18
                        · by_cases h_b18 : b 18
                          · exact hd 18 h_a18 h_b18
                          by_cases h_a19 : a 19
                          rotate_left
                          · rcases ca18 h_a18 with h | h <;> contradiction
                          by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a11 : a 11
                          rotate_left
                          · rcases ca10 h_a10 with h | h | h <;> contradiction
                          by_cases h_b11 : b 11
                          · exact hd 11 h_a11 h_b11
                          by_cases h_a19 : a 19
                          · by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a12 : a 12
                            rotate_left
                            · rcases ca11 h_a11 with h | h | h <;> contradiction
                            by_cases h_b12 : b 12
                            · exact hd 12 h_a12 h_b12
                            by_cases h_a20 : a 20
                            · by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a13 : a 13
                              rotate_left
                              · rcases ca12 h_a12 with h | h | h <;> contradiction
                              by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca13 h_a13 with h | h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                    · by_cases h_a10 : a 10
                      · by_cases h_b10 : b 10
                        · exact hd 10 h_a10 h_b10
                        by_cases h_a17 : a 17
                        · by_cases h_b17 : b 17
                          · exact hd 17 h_a17 h_b17
                          by_cases h_a18 : a 18
                          rotate_left
                          · rcases ca17 h_a17 with h | h <;> contradiction
                          by_cases h_b18 : b 18
                          · exact hd 18 h_a18 h_b18
                          by_cases h_a19 : a 19
                          rotate_left
                          · rcases ca18 h_a18 with h | h <;> contradiction
                          by_cases h_b19 : b 19
                          · exact hd 19 h_a19 h_b19
                          by_cases h_a20 : a 20
                          rotate_left
                          · rcases ca19 h_a19 with h | h <;> contradiction
                          by_cases h_b20 : b 20
                          · exact hd 20 h_a20 h_b20
                          by_cases h_a21 : a 21
                          rotate_left
                          · rcases ca20 h_a20 with h | h <;> contradiction
                          rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a18 : a 18
                          · by_cases h_b18 : b 18
                            · exact hd 18 h_a18 h_b18
                            by_cases h_a19 : a 19
                            rotate_left
                            · rcases ca18 h_a18 with h | h <;> contradiction
                            by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a11 : a 11
                            rotate_left
                            · rcases ca10 h_a10 with h | h | h <;> contradiction
                            by_cases h_b11 : b 11
                            · exact hd 11 h_a11 h_b11
                            by_cases h_a19 : a 19
                            · by_cases h_b19 : b 19
                              · exact hd 19 h_a19 h_b19
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca19 h_a19 with h | h <;> contradiction
                              by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a12 : a 12
                              rotate_left
                              · rcases ca11 h_a11 with h | h | h <;> contradiction
                              by_cases h_b12 : b 12
                              · exact hd 12 h_a12 h_b12
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_b13 : b 13
                                · exact hd 13 h_a13 h_b13
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                      · by_cases h_a3 : a 3
                        rotate_left
                        · rcases ca2 h_a2 with h | h | h <;> contradiction
                        by_cases h_a11 : a 11
                        · by_cases h_b11 : b 11
                          · exact hd 11 h_a11 h_b11
                          by_cases h_a18 : a 18
                          · by_cases h_b18 : b 18
                            · exact hd 18 h_a18 h_b18
                            by_cases h_a19 : a 19
                            rotate_left
                            · rcases ca18 h_a18 with h | h <;> contradiction
                            by_cases h_b19 : b 19
                            · exact hd 19 h_a19 h_b19
                            by_cases h_a20 : a 20
                            rotate_left
                            · rcases ca19 h_a19 with h | h <;> contradiction
                            by_cases h_b20 : b 20
                            · exact hd 20 h_a20 h_b20
                            by_cases h_a21 : a 21
                            rotate_left
                            · rcases ca20 h_a20 with h | h <;> contradiction
                            rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a19 : a 19
                            · by_cases h_b19 : b 19
                              · exact hd 19 h_a19 h_b19
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca19 h_a19 with h | h <;> contradiction
                              by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a12 : a 12
                              rotate_left
                              · rcases ca11 h_a11 with h | h | h <;> contradiction
                              by_cases h_b12 : b 12
                              · exact hd 12 h_a12 h_b12
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_b13 : b 13
                                · exact hd 13 h_a13 h_b13
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                        · by_cases h_a4 : a 4
                          rotate_left
                          · rcases ca3 h_a3 with h | h | h <;> contradiction
                          by_cases h_a12 : a 12
                          · by_cases h_b12 : b 12
                            · exact hd 12 h_a12 h_b12
                            by_cases h_a19 : a 19
                            · by_cases h_b19 : b 19
                              · exact hd 19 h_a19 h_b19
                              by_cases h_a20 : a 20
                              rotate_left
                              · rcases ca19 h_a19 with h | h <;> contradiction
                              by_cases h_b20 : b 20
                              · exact hd 20 h_a20 h_b20
                              by_cases h_a21 : a 21
                              rotate_left
                              · rcases ca20 h_a20 with h | h <;> contradiction
                              rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a13 : a 13
                                rotate_left
                                · rcases ca12 h_a12 with h | h | h <;> contradiction
                                by_cases h_b13 : b 13
                                · exact hd 13 h_a13 h_b13
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                          · by_cases h_a5 : a 5
                            rotate_left
                            · rcases ca4 h_a4 with h | h | h <;> contradiction
                            by_cases h_a13 : a 13
                            · by_cases h_b13 : b 13
                              · exact hd 13 h_a13 h_b13
                              by_cases h_a20 : a 20
                              · by_cases h_b20 : b 20
                                · exact hd 20 h_a20 h_b20
                                by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca20 h_a20 with h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                              · by_cases h_a21 : a 21
                                rotate_left
                                · rcases ca13 h_a13 with h | h | h <;> contradiction
                                rcases ca21 h_a21 with h | h <;> contradiction
                            · by_cases h_a6 : a 6
                              rotate_left
                              · rcases ca5 h_a5 with h | h | h <;> contradiction
                              rcases ca6 h_a6 with h | h | h <;> contradiction
    · by_cases h_a9 : a 9
      rotate_left
      · rcases ca0 h_a0 with h | h | h <;> contradiction
      by_cases h_b9 : b 9
      · exact hd 9 h_a9 h_b9
      by_cases h_a17 : a 17
      · by_cases h_b17 : b 17
        · exact hd 17 h_a17 h_b17
        by_cases h_a18 : a 18
        rotate_left
        · rcases ca17 h_a17 with h | h <;> contradiction
        by_cases h_b18 : b 18
        · exact hd 18 h_a18 h_b18
        by_cases h_a19 : a 19
        rotate_left
        · rcases ca18 h_a18 with h | h <;> contradiction
        by_cases h_b19 : b 19
        · exact hd 19 h_a19 h_b19
        by_cases h_a20 : a 20
        rotate_left
        · rcases ca19 h_a19 with h | h <;> contradiction
        by_cases h_b20 : b 20
        · exact hd 20 h_a20 h_b20
        by_cases h_a21 : a 21
        rotate_left
        · rcases ca20 h_a20 with h | h <;> contradiction
        by_cases h_b21 : b 21
        · exact hd 21 h_a21 h_b21
        by_cases h_a22 : a 22
        rotate_left
        · rcases ca21 h_a21 with h | h <;> contradiction
        by_cases h_b22 : b 22
        · exact hd 22 h_a22 h_b22
        by_cases h_b8 : b 8
        · by_cases h_a8 : a 8
          · exact hd 8 h_a8 h_b8
          by_cases h_b15 : b 15
          rotate_left
          · rcases cb8 h_b8 with h | h <;> contradiction
          rcases cb15 h_b15 with h | h <;> contradiction
        · by_cases h_b3 : b 3
          · by_cases h_a3 : a 3
            · exact hd 3 h_a3 h_b3
            by_cases h_b10 : b 10
            · by_cases h_a10 : a 10
              · exact hd 10 h_a10 h_b10
              by_cases h_b11 : b 11
              rotate_left
              · rcases cb10 h_b10 with h | h | h <;> contradiction
              by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_b12 : b 12
              rotate_left
              · rcases cb11 h_b11 with h | h | h <;> contradiction
              by_cases h_a12 : a 12
              · exact hd 12 h_a12 h_b12
              by_cases h_b13 : b 13
              rotate_left
              · rcases cb12 h_b12 with h | h | h <;> contradiction
              by_cases h_a13 : a 13
              · exact hd 13 h_a13 h_b13
              by_cases h_b14 : b 14
              rotate_left
              · rcases cb13 h_b13 with h | h | h <;> contradiction
              by_cases h_a14 : a 14
              · exact hd 14 h_a14 h_b14
              by_cases h_b15 : b 15
              rotate_left
              · rcases cb14 h_b14 with h | h | h <;> contradiction
              rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b11 : b 11
              · by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                by_cases h_b12 : b 12
                rotate_left
                · rcases cb11 h_b11 with h | h | h <;> contradiction
                by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b4 : b 4
                rotate_left
                · rcases cb3 h_b3 with h | h | h <;> contradiction
                by_cases h_a4 : a 4
                · exact hd 4 h_a4 h_b4
                by_cases h_b12 : b 12
                · by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b5 : b 5
                  rotate_left
                  · rcases cb4 h_b4 with h | h | h <;> contradiction
                  by_cases h_a5 : a 5
                  · exact hd 5 h_a5 h_b5
                  by_cases h_b13 : b 13
                  · by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_b2 : b 2
            · by_cases h_b10 : b 10
              rotate_left
              · rcases cb2 h_b2 with h | h | h <;> contradiction
              by_cases h_a10 : a 10
              · exact hd 10 h_a10 h_b10
              by_cases h_b11 : b 11
              rotate_left
              · rcases cb10 h_b10 with h | h | h <;> contradiction
              by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_b12 : b 12
              rotate_left
              · rcases cb11 h_b11 with h | h | h <;> contradiction
              by_cases h_a12 : a 12
              · exact hd 12 h_a12 h_b12
              by_cases h_b13 : b 13
              rotate_left
              · rcases cb12 h_b12 with h | h | h <;> contradiction
              by_cases h_a13 : a 13
              · exact hd 13 h_a13 h_b13
              by_cases h_b14 : b 14
              rotate_left
              · rcases cb13 h_b13 with h | h | h <;> contradiction
              by_cases h_a14 : a 14
              · exact hd 14 h_a14 h_b14
              by_cases h_b15 : b 15
              rotate_left
              · rcases cb14 h_b14 with h | h | h <;> contradiction
              rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b4 : b 4
              · by_cases h_a4 : a 4
                · exact hd 4 h_a4 h_b4
                by_cases h_b11 : b 11
                · by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_b12 : b 12
                  rotate_left
                  · rcases cb11 h_b11 with h | h | h <;> contradiction
                  by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b5 : b 5
                · by_cases h_a5 : a 5
                  · exact hd 5 h_a5 h_b5
                  by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b6 : b 6
                  · by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
      · by_cases h_a10 : a 10
        rotate_left
        · rcases ca9 h_a9 with h | h | h <;> contradiction
        by_cases h_b10 : b 10
        · exact hd 10 h_a10 h_b10
        by_cases h_a18 : a 18
        · by_cases h_b18 : b 18
          · exact hd 18 h_a18 h_b18
          by_cases h_a19 : a 19
          rotate_left
          · rcases ca18 h_a18 with h | h <;> contradiction
          by_cases h_b19 : b 19
          · exact hd 19 h_a19 h_b19
          by_cases h_a20 : a 20
          rotate_left
          · rcases ca19 h_a19 with h | h <;> contradiction
          by_cases h_b20 : b 20
          · exact hd 20 h_a20 h_b20
          by_cases h_a21 : a 21
          rotate_left
          · rcases ca20 h_a20 with h | h <;> contradiction
          by_cases h_b21 : b 21
          · exact hd 21 h_a21 h_b21
          by_cases h_a22 : a 22
          rotate_left
          · rcases ca21 h_a21 with h | h <;> contradiction
          by_cases h_b22 : b 22
          · exact hd 22 h_a22 h_b22
          by_cases h_b8 : b 8
          · by_cases h_a8 : a 8
            · exact hd 8 h_a8 h_b8
            by_cases h_b15 : b 15
            rotate_left
            · rcases cb8 h_b8 with h | h <;> contradiction
            rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_b2 : b 2
            · by_cases h_b3 : b 3
              rotate_left
              · rcases cb2 h_b2 with h | h | h <;> contradiction
              by_cases h_a3 : a 3
              · exact hd 3 h_a3 h_b3
              by_cases h_b11 : b 11
              · by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                by_cases h_b12 : b 12
                rotate_left
                · rcases cb11 h_b11 with h | h | h <;> contradiction
                by_cases h_a12 : a 12
                · exact hd 12 h_a12 h_b12
                by_cases h_b13 : b 13
                rotate_left
                · rcases cb12 h_b12 with h | h | h <;> contradiction
                by_cases h_a13 : a 13
                · exact hd 13 h_a13 h_b13
                by_cases h_b14 : b 14
                rotate_left
                · rcases cb13 h_b13 with h | h | h <;> contradiction
                by_cases h_a14 : a 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb14 h_b14 with h | h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b4 : b 4
                rotate_left
                · rcases cb3 h_b3 with h | h | h <;> contradiction
                by_cases h_a4 : a 4
                · exact hd 4 h_a4 h_b4
                by_cases h_b12 : b 12
                · by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b5 : b 5
                  rotate_left
                  · rcases cb4 h_b4 with h | h | h <;> contradiction
                  by_cases h_a5 : a 5
                  · exact hd 5 h_a5 h_b5
                  by_cases h_b13 : b 13
                  · by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b3 : b 3
              · by_cases h_a3 : a 3
                · exact hd 3 h_a3 h_b3
                by_cases h_b11 : b 11
                · by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  by_cases h_b12 : b 12
                  rotate_left
                  · rcases cb11 h_b11 with h | h | h <;> contradiction
                  by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b4 : b 4
                  rotate_left
                  · rcases cb3 h_b3 with h | h | h <;> contradiction
                  by_cases h_a4 : a 4
                  · exact hd 4 h_a4 h_b4
                  by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b4 : b 4
                · by_cases h_a4 : a 4
                  · exact hd 4 h_a4 h_b4
                  by_cases h_b11 : b 11
                  · by_cases h_a11 : a 11
                    · exact hd 11 h_a11 h_b11
                    by_cases h_b12 : b 12
                    rotate_left
                    · rcases cb11 h_b11 with h | h | h <;> contradiction
                    by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b5 : b 5
                  · by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b6 : b 6
                    · by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
        · by_cases h_a11 : a 11
          rotate_left
          · rcases ca10 h_a10 with h | h | h <;> contradiction
          by_cases h_b11 : b 11
          · exact hd 11 h_a11 h_b11
          by_cases h_a19 : a 19
          · by_cases h_b19 : b 19
            · exact hd 19 h_a19 h_b19
            by_cases h_a20 : a 20
            rotate_left
            · rcases ca19 h_a19 with h | h <;> contradiction
            by_cases h_b20 : b 20
            · exact hd 20 h_a20 h_b20
            by_cases h_a21 : a 21
            rotate_left
            · rcases ca20 h_a20 with h | h <;> contradiction
            by_cases h_b21 : b 21
            · exact hd 21 h_a21 h_b21
            by_cases h_a22 : a 22
            rotate_left
            · rcases ca21 h_a21 with h | h <;> contradiction
            by_cases h_b22 : b 22
            · exact hd 22 h_a22 h_b22
            by_cases h_b8 : b 8
            · by_cases h_a8 : a 8
              · exact hd 8 h_a8 h_b8
              by_cases h_b15 : b 15
              rotate_left
              · rcases cb8 h_b8 with h | h <;> contradiction
              rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_b2 : b 2
              · by_cases h_b3 : b 3
                rotate_left
                · rcases cb2 h_b2 with h | h | h <;> contradiction
                by_cases h_a3 : a 3
                · exact hd 3 h_a3 h_b3
                by_cases h_b4 : b 4
                rotate_left
                · rcases cb3 h_b3 with h | h | h <;> contradiction
                by_cases h_a4 : a 4
                · exact hd 4 h_a4 h_b4
                by_cases h_b12 : b 12
                · by_cases h_a12 : a 12
                  · exact hd 12 h_a12 h_b12
                  by_cases h_b13 : b 13
                  rotate_left
                  · rcases cb12 h_b12 with h | h | h <;> contradiction
                  by_cases h_a13 : a 13
                  · exact hd 13 h_a13 h_b13
                  by_cases h_b14 : b 14
                  rotate_left
                  · rcases cb13 h_b13 with h | h | h <;> contradiction
                  by_cases h_a14 : a 14
                  · exact hd 14 h_a14 h_b14
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb14 h_b14 with h | h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b5 : b 5
                  rotate_left
                  · rcases cb4 h_b4 with h | h | h <;> contradiction
                  by_cases h_a5 : a 5
                  · exact hd 5 h_a5 h_b5
                  by_cases h_b13 : b 13
                  · by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b3 : b 3
                · by_cases h_a3 : a 3
                  · exact hd 3 h_a3 h_b3
                  by_cases h_b4 : b 4
                  rotate_left
                  · rcases cb3 h_b3 with h | h | h <;> contradiction
                  by_cases h_a4 : a 4
                  · exact hd 4 h_a4 h_b4
                  by_cases h_b12 : b 12
                  · by_cases h_a12 : a 12
                    · exact hd 12 h_a12 h_b12
                    by_cases h_b13 : b 13
                    rotate_left
                    · rcases cb12 h_b12 with h | h | h <;> contradiction
                    by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b4 : b 4
                  · by_cases h_a4 : a 4
                    · exact hd 4 h_a4 h_b4
                    by_cases h_b12 : b 12
                    · by_cases h_a12 : a 12
                      · exact hd 12 h_a12 h_b12
                      by_cases h_b13 : b 13
                      rotate_left
                      · rcases cb12 h_b12 with h | h | h <;> contradiction
                      by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b5 : b 5
                    · by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b12 : b 12
                      · by_cases h_a12 : a 12
                        · exact hd 12 h_a12 h_b12
                        by_cases h_b13 : b 13
                        rotate_left
                        · rcases cb12 h_b12 with h | h | h <;> contradiction
                        by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      · by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
          · by_cases h_a12 : a 12
            rotate_left
            · rcases ca11 h_a11 with h | h | h <;> contradiction
            by_cases h_b12 : b 12
            · exact hd 12 h_a12 h_b12
            by_cases h_a20 : a 20
            · by_cases h_b20 : b 20
              · exact hd 20 h_a20 h_b20
              by_cases h_a21 : a 21
              rotate_left
              · rcases ca20 h_a20 with h | h <;> contradiction
              by_cases h_b21 : b 21
              · exact hd 21 h_a21 h_b21
              by_cases h_a22 : a 22
              rotate_left
              · rcases ca21 h_a21 with h | h <;> contradiction
              by_cases h_b22 : b 22
              · exact hd 22 h_a22 h_b22
              by_cases h_b8 : b 8
              · by_cases h_a8 : a 8
                · exact hd 8 h_a8 h_b8
                by_cases h_b15 : b 15
                rotate_left
                · rcases cb8 h_b8 with h | h <;> contradiction
                rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_b2 : b 2
                · by_cases h_b3 : b 3
                  rotate_left
                  · rcases cb2 h_b2 with h | h | h <;> contradiction
                  by_cases h_a3 : a 3
                  · exact hd 3 h_a3 h_b3
                  by_cases h_b4 : b 4
                  rotate_left
                  · rcases cb3 h_b3 with h | h | h <;> contradiction
                  by_cases h_a4 : a 4
                  · exact hd 4 h_a4 h_b4
                  by_cases h_b5 : b 5
                  rotate_left
                  · rcases cb4 h_b4 with h | h | h <;> contradiction
                  by_cases h_a5 : a 5
                  · exact hd 5 h_a5 h_b5
                  by_cases h_b13 : b 13
                  · by_cases h_a13 : a 13
                    · exact hd 13 h_a13 h_b13
                    by_cases h_b14 : b 14
                    rotate_left
                    · rcases cb13 h_b13 with h | h | h <;> contradiction
                    by_cases h_a14 : a 14
                    · exact hd 14 h_a14 h_b14
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb14 h_b14 with h | h | h <;> contradiction
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b3 : b 3
                  · by_cases h_a3 : a 3
                    · exact hd 3 h_a3 h_b3
                    by_cases h_b4 : b 4
                    rotate_left
                    · rcases cb3 h_b3 with h | h | h <;> contradiction
                    by_cases h_a4 : a 4
                    · exact hd 4 h_a4 h_b4
                    by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b13 : b 13
                    · by_cases h_a13 : a 13
                      · exact hd 13 h_a13 h_b13
                      by_cases h_b14 : b 14
                      rotate_left
                      · rcases cb13 h_b13 with h | h | h <;> contradiction
                      by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b4 : b 4
                    · by_cases h_a4 : a 4
                      · exact hd 4 h_a4 h_b4
                      by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b13 : b 13
                      · by_cases h_a13 : a 13
                        · exact hd 13 h_a13 h_b13
                        by_cases h_b14 : b 14
                        rotate_left
                        · rcases cb13 h_b13 with h | h | h <;> contradiction
                        by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b5 : b 5
                      · by_cases h_a5 : a 5
                        · exact hd 5 h_a5 h_b5
                        by_cases h_b13 : b 13
                        · by_cases h_a13 : a 13
                          · exact hd 13 h_a13 h_b13
                          by_cases h_b14 : b 14
                          rotate_left
                          · rcases cb13 h_b13 with h | h | h <;> contradiction
                          by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b6 : b 6
                        · by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b13 : b 13
                          · by_cases h_a13 : a 13
                            · exact hd 13 h_a13 h_b13
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb13 h_b13 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b7 : b 7
                              rotate_left
                              · rcases cb6 h_b6 with h | h | h <;> contradiction
                              by_cases h_a7 : a 7
                              · exact hd 7 h_a7 h_b7
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
            · by_cases h_a13 : a 13
              rotate_left
              · rcases ca12 h_a12 with h | h | h <;> contradiction
              by_cases h_b13 : b 13
              · exact hd 13 h_a13 h_b13
              by_cases h_a21 : a 21
              · by_cases h_b21 : b 21
                · exact hd 21 h_a21 h_b21
                by_cases h_a22 : a 22
                rotate_left
                · rcases ca21 h_a21 with h | h <;> contradiction
                by_cases h_b22 : b 22
                · exact hd 22 h_a22 h_b22
                by_cases h_b8 : b 8
                · by_cases h_a8 : a 8
                  · exact hd 8 h_a8 h_b8
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb8 h_b8 with h | h <;> contradiction
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b2 : b 2
                  · by_cases h_b3 : b 3
                    rotate_left
                    · rcases cb2 h_b2 with h | h | h <;> contradiction
                    by_cases h_a3 : a 3
                    · exact hd 3 h_a3 h_b3
                    by_cases h_b4 : b 4
                    rotate_left
                    · rcases cb3 h_b3 with h | h | h <;> contradiction
                    by_cases h_a4 : a 4
                    · exact hd 4 h_a4 h_b4
                    by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b14 : b 14
                    · by_cases h_a14 : a 14
                      · exact hd 14 h_a14 h_b14
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb14 h_b14 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b3 : b 3
                    · by_cases h_a3 : a 3
                      · exact hd 3 h_a3 h_b3
                      by_cases h_b4 : b 4
                      rotate_left
                      · rcases cb3 h_b3 with h | h | h <;> contradiction
                      by_cases h_a4 : a 4
                      · exact hd 4 h_a4 h_b4
                      by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b14 : b 14
                      · by_cases h_a14 : a 14
                        · exact hd 14 h_a14 h_b14
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb14 h_b14 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b4 : b 4
                      · by_cases h_a4 : a 4
                        · exact hd 4 h_a4 h_b4
                        by_cases h_b5 : b 5
                        rotate_left
                        · rcases cb4 h_b4 with h | h | h <;> contradiction
                        by_cases h_a5 : a 5
                        · exact hd 5 h_a5 h_b5
                        by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b14 : b 14
                        · by_cases h_a14 : a 14
                          · exact hd 14 h_a14 h_b14
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb14 h_b14 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b5 : b 5
                        · by_cases h_a5 : a 5
                          · exact hd 5 h_a5 h_b5
                          by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b14 : b 14
                          · by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b7 : b 7
                          · by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b14 : b 14
                            · by_cases h_a14 : a 14
                              · exact hd 14 h_a14 h_b14
                              by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb14 h_b14 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                            · by_cases h_b15 : b 15
                              rotate_left
                              · rcases cb7 h_b7 with h | h | h <;> contradiction
                              rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b6 : b 6
                            rotate_left
                            · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                            by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b14 : b 14
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a14 : a 14
                            · exact hd 14 h_a14 h_b14
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb14 h_b14 with h | h | h <;> contradiction
                            rcases cb15 h_b15 with h | h <;> contradiction
              · by_cases h_a14 : a 14
                rotate_left
                · rcases ca13 h_a13 with h | h | h <;> contradiction
                by_cases h_b14 : b 14
                · exact hd 14 h_a14 h_b14
                by_cases h_b8 : b 8
                · by_cases h_a8 : a 8
                  · exact hd 8 h_a8 h_b8
                  by_cases h_b15 : b 15
                  rotate_left
                  · rcases cb8 h_b8 with h | h <;> contradiction
                  by_cases h_a15 : a 15
                  · exact hd 15 h_a15 h_b15
                  by_cases h_a22 : a 22
                  rotate_left
                  · rcases ca14 h_a14 with h | h | h <;> contradiction
                  by_cases h_b22 : b 22
                  · exact hd 22 h_a22 h_b22
                  rcases cb15 h_b15 with h | h <;> contradiction
                · by_cases h_b2 : b 2
                  · by_cases h_b3 : b 3
                    rotate_left
                    · rcases cb2 h_b2 with h | h | h <;> contradiction
                    by_cases h_a3 : a 3
                    · exact hd 3 h_a3 h_b3
                    by_cases h_b4 : b 4
                    rotate_left
                    · rcases cb3 h_b3 with h | h | h <;> contradiction
                    by_cases h_a4 : a 4
                    · exact hd 4 h_a4 h_b4
                    by_cases h_b5 : b 5
                    rotate_left
                    · rcases cb4 h_b4 with h | h | h <;> contradiction
                    by_cases h_a5 : a 5
                    · exact hd 5 h_a5 h_b5
                    by_cases h_b6 : b 6
                    rotate_left
                    · rcases cb5 h_b5 with h | h | h <;> contradiction
                    by_cases h_a6 : a 6
                    · exact hd 6 h_a6 h_b6
                    by_cases h_b7 : b 7
                    rotate_left
                    · rcases cb6 h_b6 with h | h | h <;> contradiction
                    by_cases h_a7 : a 7
                    · exact hd 7 h_a7 h_b7
                    by_cases h_b15 : b 15
                    rotate_left
                    · rcases cb7 h_b7 with h | h | h <;> contradiction
                    by_cases h_a15 : a 15
                    · exact hd 15 h_a15 h_b15
                    by_cases h_a22 : a 22
                    rotate_left
                    · rcases ca14 h_a14 with h | h | h <;> contradiction
                    by_cases h_b22 : b 22
                    · exact hd 22 h_a22 h_b22
                    rcases cb15 h_b15 with h | h <;> contradiction
                  · by_cases h_b3 : b 3
                    · by_cases h_a3 : a 3
                      · exact hd 3 h_a3 h_b3
                      by_cases h_b4 : b 4
                      rotate_left
                      · rcases cb3 h_b3 with h | h | h <;> contradiction
                      by_cases h_a4 : a 4
                      · exact hd 4 h_a4 h_b4
                      by_cases h_b5 : b 5
                      rotate_left
                      · rcases cb4 h_b4 with h | h | h <;> contradiction
                      by_cases h_a5 : a 5
                      · exact hd 5 h_a5 h_b5
                      by_cases h_b6 : b 6
                      rotate_left
                      · rcases cb5 h_b5 with h | h | h <;> contradiction
                      by_cases h_a6 : a 6
                      · exact hd 6 h_a6 h_b6
                      by_cases h_b7 : b 7
                      rotate_left
                      · rcases cb6 h_b6 with h | h | h <;> contradiction
                      by_cases h_a7 : a 7
                      · exact hd 7 h_a7 h_b7
                      by_cases h_b15 : b 15
                      rotate_left
                      · rcases cb7 h_b7 with h | h | h <;> contradiction
                      by_cases h_a15 : a 15
                      · exact hd 15 h_a15 h_b15
                      by_cases h_a22 : a 22
                      rotate_left
                      · rcases ca14 h_a14 with h | h | h <;> contradiction
                      by_cases h_b22 : b 22
                      · exact hd 22 h_a22 h_b22
                      rcases cb15 h_b15 with h | h <;> contradiction
                    · by_cases h_b4 : b 4
                      · by_cases h_a4 : a 4
                        · exact hd 4 h_a4 h_b4
                        by_cases h_b5 : b 5
                        rotate_left
                        · rcases cb4 h_b4 with h | h | h <;> contradiction
                        by_cases h_a5 : a 5
                        · exact hd 5 h_a5 h_b5
                        by_cases h_b6 : b 6
                        rotate_left
                        · rcases cb5 h_b5 with h | h | h <;> contradiction
                        by_cases h_a6 : a 6
                        · exact hd 6 h_a6 h_b6
                        by_cases h_b7 : b 7
                        rotate_left
                        · rcases cb6 h_b6 with h | h | h <;> contradiction
                        by_cases h_a7 : a 7
                        · exact hd 7 h_a7 h_b7
                        by_cases h_b15 : b 15
                        rotate_left
                        · rcases cb7 h_b7 with h | h | h <;> contradiction
                        by_cases h_a15 : a 15
                        · exact hd 15 h_a15 h_b15
                        by_cases h_a22 : a 22
                        rotate_left
                        · rcases ca14 h_a14 with h | h | h <;> contradiction
                        by_cases h_b22 : b 22
                        · exact hd 22 h_a22 h_b22
                        rcases cb15 h_b15 with h | h <;> contradiction
                      · by_cases h_b5 : b 5
                        · by_cases h_a5 : a 5
                          · exact hd 5 h_a5 h_b5
                          by_cases h_b6 : b 6
                          rotate_left
                          · rcases cb5 h_b5 with h | h | h <;> contradiction
                          by_cases h_a6 : a 6
                          · exact hd 6 h_a6 h_b6
                          by_cases h_b7 : b 7
                          rotate_left
                          · rcases cb6 h_b6 with h | h | h <;> contradiction
                          by_cases h_a7 : a 7
                          · exact hd 7 h_a7 h_b7
                          by_cases h_b15 : b 15
                          rotate_left
                          · rcases cb7 h_b7 with h | h | h <;> contradiction
                          by_cases h_a15 : a 15
                          · exact hd 15 h_a15 h_b15
                          by_cases h_a22 : a 22
                          rotate_left
                          · rcases ca14 h_a14 with h | h | h <;> contradiction
                          by_cases h_b22 : b 22
                          · exact hd 22 h_a22 h_b22
                          rcases cb15 h_b15 with h | h <;> contradiction
                        · by_cases h_b6 : b 6
                          · by_cases h_a6 : a 6
                            · exact hd 6 h_a6 h_b6
                            by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb6 h_b6 with h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            by_cases h_a15 : a 15
                            · exact hd 15 h_a15 h_b15
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca14 h_a14 with h | h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            rcases cb15 h_b15 with h | h <;> contradiction
                          · by_cases h_b7 : b 7
                            rotate_left
                            · rcases cb1 h_b1 with h | h | h | h | h | h | h <;> contradiction
                            by_cases h_a7 : a 7
                            · exact hd 7 h_a7 h_b7
                            by_cases h_b15 : b 15
                            rotate_left
                            · rcases cb7 h_b7 with h | h | h <;> contradiction
                            by_cases h_a15 : a 15
                            · exact hd 15 h_a15 h_b15
                            by_cases h_a22 : a 22
                            rotate_left
                            · rcases ca14 h_a14 with h | h | h <;> contradiction
                            by_cases h_b22 : b 22
                            · exact hd 22 h_a22 h_b22
                            rcases cb15 h_b15 with h | h <;> contradiction

end PEqualNP.Outside.L_lib_28068

theorem PEqualNP.Outside.L_lib_28068 : (let N : List (List ℕ) := [[2, 9, 16], [2, 3, 4, 5, 6, 7, 8], [3, 9, 10], [4, 10, 11], [5, 11, 12], [6, 12, 13], [7, 13, 14], [8, 14, 15], [0, 15], [10, 16, 17], [11, 17, 18], [12, 18, 19], [13, 19, 20], [14, 20, 21], [15, 21, 22], [0, 22], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hst, hd⟩
  exact PEqualNP.Outside.L_lib_28068.core (fun v => ∃ i, p i = v) (fun v => ∃ i, q i = v) ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hst i).1, i + 1, rfl⟩)
    (fun v ⟨i, hi⟩ => ⟨q (i + 1), hi ▸ (hst i).2, i + 1, rfl⟩)
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hd i j (hi.trans hj.symm))

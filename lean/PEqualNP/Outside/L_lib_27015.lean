import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27015

theorem core (a b : ℕ → Prop) (ha0 : a 0) (hb0 : b 1)
    (hca : ∀ v, a v → ∃ w ∈ ([[2, 7], [2, 3, 4, 5, 6], [3, 7], [4, 7, 8], [5, 9], [6, 9, 10], [0, 10, 11], [1, 8], [1, 4, 9], [1, 10], [1, 6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).getD v [], a w)
    (hcb : ∀ v, b v → ∃ w ∈ ([[2, 7], [2, 3, 4, 5, 6], [3, 7], [4, 7, 8], [5, 9], [6, 9, 10], [0, 10, 11], [1, 8], [1, 4, 9], [1, 10], [1, 6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]] : List (List ℕ)).getD v [], b w)
    (hd : ∀ v, a v → b v → False) : False := by
  have ca0 : a 0 → a 2 ∨ a 7 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 0 h
    change w ∈ ([2, 7] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca1 : a 1 → a 2 ∨ a 3 ∨ a 4 ∨ a 5 ∨ a 6 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 1 h
    change w ∈ ([2, 3, 4, 5, 6] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (Or.inl hw'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hw'))))
  have ca2 : a 2 → a 3 ∨ a 7 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 2 h
    change w ∈ ([3, 7] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca3 : a 3 → a 4 ∨ a 7 ∨ a 8 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 3 h
    change w ∈ ([4, 7, 8] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca4 : a 4 → a 5 ∨ a 9 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 4 h
    change w ∈ ([5, 9] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca5 : a 5 → a 6 ∨ a 9 ∨ a 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 5 h
    change w ∈ ([6, 9, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca6 : a 6 → a 0 ∨ a 10 ∨ a 11 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 6 h
    change w ∈ ([0, 10, 11] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca7 : a 7 → a 1 ∨ a 8 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 7 h
    change w ∈ ([1, 8] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca8 : a 8 → a 1 ∨ a 4 ∨ a 9 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 8 h
    change w ∈ ([1, 4, 9] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca9 : a 9 → a 1 ∨ a 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 9 h
    change w ∈ ([1, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have ca10 : a 10 → a 1 ∨ a 6 ∨ a 11 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 10 h
    change w ∈ ([1, 6, 11] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have ca11 : a 11 → a 0 ∨ a 1 ∨ a 2 ∨ a 3 ∨ a 4 ∨ a 5 ∨ a 6 ∨ a 7 ∨ a 8 ∨ a 9 ∨ a 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hca 11 h
    change w ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (Or.inl hw'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw'))))))))))
  have cb0 : b 0 → b 2 ∨ b 7 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 0 h
    change w ∈ ([2, 7] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb1 : b 1 → b 2 ∨ b 3 ∨ b 4 ∨ b 5 ∨ b 6 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 1 h
    change w ∈ ([2, 3, 4, 5, 6] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (Or.inl hw'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hw'))))
  have cb2 : b 2 → b 3 ∨ b 7 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 2 h
    change w ∈ ([3, 7] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb3 : b 3 → b 4 ∨ b 7 ∨ b 8 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 3 h
    change w ∈ ([4, 7, 8] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb4 : b 4 → b 5 ∨ b 9 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 4 h
    change w ∈ ([5, 9] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb5 : b 5 → b 6 ∨ b 9 ∨ b 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 5 h
    change w ∈ ([6, 9, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb6 : b 6 → b 0 ∨ b 10 ∨ b 11 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 6 h
    change w ∈ ([0, 10, 11] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb7 : b 7 → b 1 ∨ b 8 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 7 h
    change w ∈ ([1, 8] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb8 : b 8 → b 1 ∨ b 4 ∨ b 9 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 8 h
    change w ∈ ([1, 4, 9] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb9 : b 9 → b 1 ∨ b 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 9 h
    change w ∈ ([1, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (hw')
  have cb10 : b 10 → b 1 ∨ b 6 ∨ b 11 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 10 h
    change w ∈ ([1, 6, 11] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (hw'))
  have cb11 : b 11 → b 0 ∨ b 1 ∨ b 2 ∨ b 3 ∨ b 4 ∨ b 5 ∨ b 6 ∨ b 7 ∨ b 8 ∨ b 9 ∨ b 10 := fun h => by
    obtain ⟨w, hw, hw'⟩ := hcb 11 h
    change w ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hw'
    · exact Or.inr (Or.inl hw')
    · exact Or.inr (Or.inr (Or.inl hw'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hw')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw'))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw')))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw'))))))))))
  have h_a0 := ha0
  have h_b1 := hb0
  by_cases h_b0 : b 0
  · exact hd 0 h_a0 h_b0
  by_cases h_a1 : a 1
  · exact hd 1 h_a1 h_b1
  by_cases h_a2 : a 2
  · by_cases h_b2 : b 2
    · exact hd 2 h_a2 h_b2
    by_cases h_b3 : b 3
    · by_cases h_a3 : a 3
      · exact hd 3 h_a3 h_b3
      by_cases h_a7 : a 7
      rotate_left
      · rcases ca2 h_a2 with h | h <;> contradiction
      by_cases h_b7 : b 7
      · exact hd 7 h_a7 h_b7
      by_cases h_a8 : a 8
      rotate_left
      · rcases ca7 h_a7 with h | h <;> contradiction
      by_cases h_b8 : b 8
      · exact hd 8 h_a8 h_b8
      by_cases h_b4 : b 4
      rotate_left
      · rcases cb3 h_b3 with h | h | h <;> contradiction
      by_cases h_a4 : a 4
      · exact hd 4 h_a4 h_b4
      by_cases h_a9 : a 9
      rotate_left
      · rcases ca8 h_a8 with h | h | h <;> contradiction
      by_cases h_b9 : b 9
      · exact hd 9 h_a9 h_b9
      by_cases h_b5 : b 5
      rotate_left
      · rcases cb4 h_b4 with h | h <;> contradiction
      by_cases h_a5 : a 5
      · exact hd 5 h_a5 h_b5
      by_cases h_a10 : a 10
      rotate_left
      · rcases ca9 h_a9 with h | h <;> contradiction
      by_cases h_b10 : b 10
      · exact hd 10 h_a10 h_b10
      by_cases h_b6 : b 6
      rotate_left
      · rcases cb5 h_b5 with h | h | h <;> contradiction
      by_cases h_a6 : a 6
      · exact hd 6 h_a6 h_b6
      by_cases h_b11 : b 11
      rotate_left
      · rcases cb6 h_b6 with h | h | h <;> contradiction
      by_cases h_a11 : a 11
      · exact hd 11 h_a11 h_b11
      rcases ca10 h_a10 with h | h | h <;> contradiction
    · by_cases h_b4 : b 4
      · by_cases h_a4 : a 4
        · exact hd 4 h_a4 h_b4
        by_cases h_a3 : a 3
        · by_cases h_a7 : a 7
          · by_cases h_b7 : b 7
            · exact hd 7 h_a7 h_b7
            by_cases h_a8 : a 8
            rotate_left
            · rcases ca7 h_a7 with h | h <;> contradiction
            by_cases h_b8 : b 8
            · exact hd 8 h_a8 h_b8
            by_cases h_a9 : a 9
            rotate_left
            · rcases ca8 h_a8 with h | h | h <;> contradiction
            by_cases h_b9 : b 9
            · exact hd 9 h_a9 h_b9
            by_cases h_b5 : b 5
            rotate_left
            · rcases cb4 h_b4 with h | h <;> contradiction
            by_cases h_a5 : a 5
            · exact hd 5 h_a5 h_b5
            by_cases h_a10 : a 10
            rotate_left
            · rcases ca9 h_a9 with h | h <;> contradiction
            by_cases h_b10 : b 10
            · exact hd 10 h_a10 h_b10
            by_cases h_b6 : b 6
            rotate_left
            · rcases cb5 h_b5 with h | h | h <;> contradiction
            by_cases h_a6 : a 6
            · exact hd 6 h_a6 h_b6
            by_cases h_b11 : b 11
            rotate_left
            · rcases cb6 h_b6 with h | h | h <;> contradiction
            by_cases h_a11 : a 11
            · exact hd 11 h_a11 h_b11
            rcases ca10 h_a10 with h | h | h <;> contradiction
          · by_cases h_a8 : a 8
            rotate_left
            · rcases ca3 h_a3 with h | h | h <;> contradiction
            by_cases h_b8 : b 8
            · exact hd 8 h_a8 h_b8
            by_cases h_a9 : a 9
            rotate_left
            · rcases ca8 h_a8 with h | h | h <;> contradiction
            by_cases h_b9 : b 9
            · exact hd 9 h_a9 h_b9
            by_cases h_b5 : b 5
            rotate_left
            · rcases cb4 h_b4 with h | h <;> contradiction
            by_cases h_a5 : a 5
            · exact hd 5 h_a5 h_b5
            by_cases h_a10 : a 10
            rotate_left
            · rcases ca9 h_a9 with h | h <;> contradiction
            by_cases h_b10 : b 10
            · exact hd 10 h_a10 h_b10
            by_cases h_b6 : b 6
            rotate_left
            · rcases cb5 h_b5 with h | h | h <;> contradiction
            by_cases h_a6 : a 6
            · exact hd 6 h_a6 h_b6
            by_cases h_b11 : b 11
            rotate_left
            · rcases cb6 h_b6 with h | h | h <;> contradiction
            by_cases h_a11 : a 11
            · exact hd 11 h_a11 h_b11
            rcases ca10 h_a10 with h | h | h <;> contradiction
        · by_cases h_a7 : a 7
          rotate_left
          · rcases ca2 h_a2 with h | h <;> contradiction
          by_cases h_b7 : b 7
          · exact hd 7 h_a7 h_b7
          by_cases h_a8 : a 8
          rotate_left
          · rcases ca7 h_a7 with h | h <;> contradiction
          by_cases h_b8 : b 8
          · exact hd 8 h_a8 h_b8
          by_cases h_a9 : a 9
          rotate_left
          · rcases ca8 h_a8 with h | h | h <;> contradiction
          by_cases h_b9 : b 9
          · exact hd 9 h_a9 h_b9
          by_cases h_b5 : b 5
          rotate_left
          · rcases cb4 h_b4 with h | h <;> contradiction
          by_cases h_a5 : a 5
          · exact hd 5 h_a5 h_b5
          by_cases h_a10 : a 10
          rotate_left
          · rcases ca9 h_a9 with h | h <;> contradiction
          by_cases h_b10 : b 10
          · exact hd 10 h_a10 h_b10
          by_cases h_b6 : b 6
          rotate_left
          · rcases cb5 h_b5 with h | h | h <;> contradiction
          by_cases h_a6 : a 6
          · exact hd 6 h_a6 h_b6
          by_cases h_b11 : b 11
          rotate_left
          · rcases cb6 h_b6 with h | h | h <;> contradiction
          by_cases h_a11 : a 11
          · exact hd 11 h_a11 h_b11
          rcases ca10 h_a10 with h | h | h <;> contradiction
      · by_cases h_b5 : b 5
        · by_cases h_a5 : a 5
          · exact hd 5 h_a5 h_b5
          by_cases h_a3 : a 3
          · by_cases h_a4 : a 4
            · by_cases h_a9 : a 9
              rotate_left
              · rcases ca4 h_a4 with h | h <;> contradiction
              by_cases h_b9 : b 9
              · exact hd 9 h_a9 h_b9
              by_cases h_a10 : a 10
              rotate_left
              · rcases ca9 h_a9 with h | h <;> contradiction
              by_cases h_b10 : b 10
              · exact hd 10 h_a10 h_b10
              by_cases h_b6 : b 6
              rotate_left
              · rcases cb5 h_b5 with h | h | h <;> contradiction
              by_cases h_a6 : a 6
              · exact hd 6 h_a6 h_b6
              by_cases h_b11 : b 11
              rotate_left
              · rcases cb6 h_b6 with h | h | h <;> contradiction
              by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              rcases ca10 h_a10 with h | h | h <;> contradiction
            · by_cases h_a7 : a 7
              · by_cases h_b7 : b 7
                · exact hd 7 h_a7 h_b7
                by_cases h_a8 : a 8
                rotate_left
                · rcases ca7 h_a7 with h | h <;> contradiction
                by_cases h_b8 : b 8
                · exact hd 8 h_a8 h_b8
                by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_b6 : b 6
                rotate_left
                · rcases cb5 h_b5 with h | h | h <;> contradiction
                by_cases h_a6 : a 6
                · exact hd 6 h_a6 h_b6
                by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                rcases ca10 h_a10 with h | h | h <;> contradiction
              · by_cases h_a8 : a 8
                rotate_left
                · rcases ca3 h_a3 with h | h | h <;> contradiction
                by_cases h_b8 : b 8
                · exact hd 8 h_a8 h_b8
                by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_b6 : b 6
                rotate_left
                · rcases cb5 h_b5 with h | h | h <;> contradiction
                by_cases h_a6 : a 6
                · exact hd 6 h_a6 h_b6
                by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                rcases ca10 h_a10 with h | h | h <;> contradiction
          · by_cases h_a7 : a 7
            rotate_left
            · rcases ca2 h_a2 with h | h <;> contradiction
            by_cases h_b7 : b 7
            · exact hd 7 h_a7 h_b7
            by_cases h_a8 : a 8
            rotate_left
            · rcases ca7 h_a7 with h | h <;> contradiction
            by_cases h_b8 : b 8
            · exact hd 8 h_a8 h_b8
            by_cases h_b6 : b 6
            · by_cases h_a6 : a 6
              · exact hd 6 h_a6 h_b6
              by_cases h_b10 : b 10
              · by_cases h_a10 : a 10
                · exact hd 10 h_a10 h_b10
                by_cases h_a4 : a 4
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca8 h_a8 with h | h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
              · by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                by_cases h_a4 : a 4
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  rcases ca10 h_a10 with h | h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca8 h_a8 with h | h | h <;> contradiction
                  by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  rcases ca10 h_a10 with h | h | h <;> contradiction
            · by_cases h_b9 : b 9
              · by_cases h_a9 : a 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a4 : a 4
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                rcases ca4 h_a4 with h | h <;> contradiction
              · by_cases h_b10 : b 10
                rotate_left
                · rcases cb5 h_b5 with h | h | h <;> contradiction
                by_cases h_a10 : a 10
                · exact hd 10 h_a10 h_b10
                by_cases h_a4 : a 4
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca8 h_a8 with h | h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
        · by_cases h_b6 : b 6
          rotate_left
          · rcases cb1 h_b1 with h | h | h | h | h <;> contradiction
          by_cases h_a6 : a 6
          · exact hd 6 h_a6 h_b6
          by_cases h_a3 : a 3
          · by_cases h_a4 : a 4
            · by_cases h_a5 : a 5
              · by_cases h_a9 : a 9
                · by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  by_cases h_b10 : b 10
                  · exact hd 10 h_a10 h_b10
                  by_cases h_b11 : b 11
                  rotate_left
                  · rcases cb6 h_b6 with h | h | h <;> contradiction
                  by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  rcases ca10 h_a10 with h | h | h <;> contradiction
                · by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca5 h_a5 with h | h | h <;> contradiction
                  by_cases h_b10 : b 10
                  · exact hd 10 h_a10 h_b10
                  by_cases h_b11 : b 11
                  rotate_left
                  · rcases cb6 h_b6 with h | h | h <;> contradiction
                  by_cases h_a11 : a 11
                  · exact hd 11 h_a11 h_b11
                  rcases ca10 h_a10 with h | h | h <;> contradiction
              · by_cases h_a9 : a 9
                rotate_left
                · rcases ca4 h_a4 with h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                rcases ca10 h_a10 with h | h | h <;> contradiction
            · by_cases h_a7 : a 7
              · by_cases h_b7 : b 7
                · exact hd 7 h_a7 h_b7
                by_cases h_a8 : a 8
                rotate_left
                · rcases ca7 h_a7 with h | h <;> contradiction
                by_cases h_b8 : b 8
                · exact hd 8 h_a8 h_b8
                by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                rcases ca10 h_a10 with h | h | h <;> contradiction
              · by_cases h_a8 : a 8
                rotate_left
                · rcases ca3 h_a3 with h | h | h <;> contradiction
                by_cases h_b8 : b 8
                · exact hd 8 h_a8 h_b8
                by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                by_cases h_b10 : b 10
                · exact hd 10 h_a10 h_b10
                by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                rcases ca10 h_a10 with h | h | h <;> contradiction
          · by_cases h_a7 : a 7
            rotate_left
            · rcases ca2 h_a2 with h | h <;> contradiction
            by_cases h_b7 : b 7
            · exact hd 7 h_a7 h_b7
            by_cases h_a8 : a 8
            rotate_left
            · rcases ca7 h_a7 with h | h <;> contradiction
            by_cases h_b8 : b 8
            · exact hd 8 h_a8 h_b8
            by_cases h_b10 : b 10
            · by_cases h_a10 : a 10
              · exact hd 10 h_a10 h_b10
              by_cases h_a4 : a 4
              · by_cases h_a5 : a 5
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca5 h_a5 with h | h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
              · by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                rcases ca9 h_a9 with h | h <;> contradiction
            · by_cases h_b11 : b 11
              rotate_left
              · rcases cb6 h_b6 with h | h | h <;> contradiction
              by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_a4 : a 4
              · by_cases h_a5 : a 5
                · by_cases h_a9 : a 9
                  · by_cases h_b9 : b 9
                    · exact hd 9 h_a9 h_b9
                    by_cases h_a10 : a 10
                    rotate_left
                    · rcases ca9 h_a9 with h | h <;> contradiction
                    rcases ca10 h_a10 with h | h | h <;> contradiction
                  · by_cases h_a10 : a 10
                    rotate_left
                    · rcases ca5 h_a5 with h | h | h <;> contradiction
                    rcases ca10 h_a10 with h | h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  rcases ca10 h_a10 with h | h | h <;> contradiction
              · by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                rcases ca10 h_a10 with h | h | h <;> contradiction
  · by_cases h_a7 : a 7
    rotate_left
    · rcases ca0 h_a0 with h | h <;> contradiction
    by_cases h_b7 : b 7
    · exact hd 7 h_a7 h_b7
    by_cases h_a8 : a 8
    rotate_left
    · rcases ca7 h_a7 with h | h <;> contradiction
    by_cases h_b8 : b 8
    · exact hd 8 h_a8 h_b8
    by_cases h_b2 : b 2
    · by_cases h_b3 : b 3
      rotate_left
      · rcases cb2 h_b2 with h | h <;> contradiction
      by_cases h_a3 : a 3
      · exact hd 3 h_a3 h_b3
      by_cases h_b4 : b 4
      rotate_left
      · rcases cb3 h_b3 with h | h | h <;> contradiction
      by_cases h_a4 : a 4
      · exact hd 4 h_a4 h_b4
      by_cases h_a9 : a 9
      rotate_left
      · rcases ca8 h_a8 with h | h | h <;> contradiction
      by_cases h_b9 : b 9
      · exact hd 9 h_a9 h_b9
      by_cases h_b5 : b 5
      rotate_left
      · rcases cb4 h_b4 with h | h <;> contradiction
      by_cases h_a5 : a 5
      · exact hd 5 h_a5 h_b5
      by_cases h_a10 : a 10
      rotate_left
      · rcases ca9 h_a9 with h | h <;> contradiction
      by_cases h_b10 : b 10
      · exact hd 10 h_a10 h_b10
      by_cases h_b6 : b 6
      rotate_left
      · rcases cb5 h_b5 with h | h | h <;> contradiction
      by_cases h_a6 : a 6
      · exact hd 6 h_a6 h_b6
      by_cases h_b11 : b 11
      rotate_left
      · rcases cb6 h_b6 with h | h | h <;> contradiction
      by_cases h_a11 : a 11
      · exact hd 11 h_a11 h_b11
      rcases ca10 h_a10 with h | h | h <;> contradiction
    · by_cases h_b3 : b 3
      · by_cases h_a3 : a 3
        · exact hd 3 h_a3 h_b3
        by_cases h_b4 : b 4
        rotate_left
        · rcases cb3 h_b3 with h | h | h <;> contradiction
        by_cases h_a4 : a 4
        · exact hd 4 h_a4 h_b4
        by_cases h_a9 : a 9
        rotate_left
        · rcases ca8 h_a8 with h | h | h <;> contradiction
        by_cases h_b9 : b 9
        · exact hd 9 h_a9 h_b9
        by_cases h_b5 : b 5
        rotate_left
        · rcases cb4 h_b4 with h | h <;> contradiction
        by_cases h_a5 : a 5
        · exact hd 5 h_a5 h_b5
        by_cases h_a10 : a 10
        rotate_left
        · rcases ca9 h_a9 with h | h <;> contradiction
        by_cases h_b10 : b 10
        · exact hd 10 h_a10 h_b10
        by_cases h_b6 : b 6
        rotate_left
        · rcases cb5 h_b5 with h | h | h <;> contradiction
        by_cases h_a6 : a 6
        · exact hd 6 h_a6 h_b6
        by_cases h_b11 : b 11
        rotate_left
        · rcases cb6 h_b6 with h | h | h <;> contradiction
        by_cases h_a11 : a 11
        · exact hd 11 h_a11 h_b11
        rcases ca10 h_a10 with h | h | h <;> contradiction
      · by_cases h_b4 : b 4
        · by_cases h_a4 : a 4
          · exact hd 4 h_a4 h_b4
          by_cases h_a9 : a 9
          rotate_left
          · rcases ca8 h_a8 with h | h | h <;> contradiction
          by_cases h_b9 : b 9
          · exact hd 9 h_a9 h_b9
          by_cases h_b5 : b 5
          rotate_left
          · rcases cb4 h_b4 with h | h <;> contradiction
          by_cases h_a5 : a 5
          · exact hd 5 h_a5 h_b5
          by_cases h_a10 : a 10
          rotate_left
          · rcases ca9 h_a9 with h | h <;> contradiction
          by_cases h_b10 : b 10
          · exact hd 10 h_a10 h_b10
          by_cases h_b6 : b 6
          rotate_left
          · rcases cb5 h_b5 with h | h | h <;> contradiction
          by_cases h_a6 : a 6
          · exact hd 6 h_a6 h_b6
          by_cases h_b11 : b 11
          rotate_left
          · rcases cb6 h_b6 with h | h | h <;> contradiction
          by_cases h_a11 : a 11
          · exact hd 11 h_a11 h_b11
          rcases ca10 h_a10 with h | h | h <;> contradiction
        · by_cases h_b5 : b 5
          · by_cases h_a5 : a 5
            · exact hd 5 h_a5 h_b5
            by_cases h_b6 : b 6
            · by_cases h_a6 : a 6
              · exact hd 6 h_a6 h_b6
              by_cases h_b10 : b 10
              · by_cases h_a10 : a 10
                · exact hd 10 h_a10 h_b10
                by_cases h_a4 : a 4
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca8 h_a8 with h | h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
              · by_cases h_b11 : b 11
                rotate_left
                · rcases cb6 h_b6 with h | h | h <;> contradiction
                by_cases h_a11 : a 11
                · exact hd 11 h_a11 h_b11
                by_cases h_a4 : a 4
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  rcases ca10 h_a10 with h | h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca8 h_a8 with h | h | h <;> contradiction
                  by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  rcases ca10 h_a10 with h | h | h <;> contradiction
            · by_cases h_b9 : b 9
              · by_cases h_a9 : a 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a4 : a 4
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                rcases ca4 h_a4 with h | h <;> contradiction
              · by_cases h_b10 : b 10
                rotate_left
                · rcases cb5 h_b5 with h | h | h <;> contradiction
                by_cases h_a10 : a 10
                · exact hd 10 h_a10 h_b10
                by_cases h_a4 : a 4
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca8 h_a8 with h | h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
          · by_cases h_b6 : b 6
            rotate_left
            · rcases cb1 h_b1 with h | h | h | h | h <;> contradiction
            by_cases h_a6 : a 6
            · exact hd 6 h_a6 h_b6
            by_cases h_b10 : b 10
            · by_cases h_a10 : a 10
              · exact hd 10 h_a10 h_b10
              by_cases h_a4 : a 4
              · by_cases h_a5 : a 5
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca5 h_a5 with h | h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  rcases ca9 h_a9 with h | h <;> contradiction
              · by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                rcases ca9 h_a9 with h | h <;> contradiction
            · by_cases h_b11 : b 11
              rotate_left
              · rcases cb6 h_b6 with h | h | h <;> contradiction
              by_cases h_a11 : a 11
              · exact hd 11 h_a11 h_b11
              by_cases h_a4 : a 4
              · by_cases h_a5 : a 5
                · by_cases h_a9 : a 9
                  · by_cases h_b9 : b 9
                    · exact hd 9 h_a9 h_b9
                    by_cases h_a10 : a 10
                    rotate_left
                    · rcases ca9 h_a9 with h | h <;> contradiction
                    rcases ca10 h_a10 with h | h | h <;> contradiction
                  · by_cases h_a10 : a 10
                    rotate_left
                    · rcases ca5 h_a5 with h | h | h <;> contradiction
                    rcases ca10 h_a10 with h | h | h <;> contradiction
                · by_cases h_a9 : a 9
                  rotate_left
                  · rcases ca4 h_a4 with h | h <;> contradiction
                  by_cases h_b9 : b 9
                  · exact hd 9 h_a9 h_b9
                  by_cases h_a10 : a 10
                  rotate_left
                  · rcases ca9 h_a9 with h | h <;> contradiction
                  rcases ca10 h_a10 with h | h | h <;> contradiction
              · by_cases h_a9 : a 9
                rotate_left
                · rcases ca8 h_a8 with h | h | h <;> contradiction
                by_cases h_b9 : b 9
                · exact hd 9 h_a9 h_b9
                by_cases h_a10 : a 10
                rotate_left
                · rcases ca9 h_a9 with h | h <;> contradiction
                rcases ca10 h_a10 with h | h | h <;> contradiction

end PEqualNP.Outside.L_lib_27015

theorem PEqualNP.Outside.L_lib_27015 : (let N : List (List ℕ) := [[2, 7], [2, 3, 4, 5, 6], [3, 7], [4, 7, 8], [5, 9], [6, 9, 10], [0, 10, 11], [1, 8], [1, 4, 9], [1, 10], [1, 6, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hst, hd⟩
  exact PEqualNP.Outside.L_lib_27015.core (fun v => ∃ i, p i = v) (fun v => ∃ i, q i = v) ⟨0, hp0⟩ ⟨0, hq0⟩
    (fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hst i).1, i + 1, rfl⟩)
    (fun v ⟨i, hi⟩ => ⟨q (i + 1), hi ▸ (hst i).2, i + 1, rfl⟩)
    (fun v ⟨i, hi⟩ ⟨j, hj⟩ => hd i j (hi.trans hj.symm))

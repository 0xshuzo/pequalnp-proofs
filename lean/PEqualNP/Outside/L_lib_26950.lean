import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26950 : (let N : List (List ℕ) := [[3, 5], [0, 3], [0, 4], [2, 4, 5], [0, 5], [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N ⟨p, q, hp0, hq0, step, apart⟩
  have hit :
      ∀ a ∈ N.getD 1 [], ∀ b ∈ N.getD a [], ∀ c ∈ N.getD b [],
      ∀ x ∈ N.getD 2 [], ∀ y ∈ N.getD x [], ∀ z ∈ N.getD y [],
      ∃ v ∈ [1, a, b, c], v ∈ [2, x, y, z] := by
    dsimp only [N]
    decide +kernel
  rw [← hp0, ← hq0] at hit
  obtain ⟨v, hvp, hvq⟩ := hit _ (step 0).1 _ (step 1).1 _ (step 2).1
    _ (step 0).2 _ (step 1).2 _ (step 2).2
  change v ∈ [0, 1, 2, 3].map p at hvp
  change v ∈ [0, 1, 2, 3].map q at hvq
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hvp
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hvq
  exact apart i j (hi.trans hj.symm)

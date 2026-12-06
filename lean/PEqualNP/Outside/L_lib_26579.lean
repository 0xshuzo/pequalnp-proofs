import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26579 : let N : List (List ℕ) := [[2, 4, 5], [0, 2], [3, 5], [0, 4], [1, 5], [0, 1, 2, 3, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 3 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, walk, apart⟩
  have step := (walk 0).1
  rw [hp0] at step
  change p 1 ∈ [0, 2] at step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at step
  rcases step with hp1 | hp1
  · have step := (walk 0).2
    rw [hq0] at step
    change q 1 ∈ [0, 4] at step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at step
    rcases step with hq1 | hq1
    · exact apart 1 1 (hp1.trans hq1.symm)
    · have step := (walk 1).2
      rw [hq1] at step
      change q 2 ∈ [1, 5] at step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with hq2 | hq2
      · exact apart 0 2 (hp0.trans hq2.symm)
      · have step := (walk 1).1
        rw [hp1] at step
        change p 2 ∈ [2, 4, 5] at step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at step
        rcases step with hp2 | hp2 | hp2
        · have step := (walk 2).1
          rw [hp2] at step
          change p 3 ∈ [3, 5] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hp3 | hp3
          · exact apart 3 0 (hp3.trans hq0.symm)
          · exact apart 3 2 (hp3.trans hq2.symm)
        · exact apart 2 1 (hp2.trans hq1.symm)
        · exact apart 2 2 (hp2.trans hq2.symm)
  · have step := (walk 1).1
    rw [hp1] at step
    change p 2 ∈ [3, 5] at step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at step
    rcases step with hp2 | hp2
    · exact apart 2 0 (hp2.trans hq0.symm)
    · have step := (walk 0).2
      rw [hq0] at step
      change q 1 ∈ [0, 4] at step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with hq1 | hq1
      · have step := (walk 1).2
        rw [hq1] at step
        change q 2 ∈ [2, 4, 5] at step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at step
        rcases step with hq2 | hq2 | hq2
        · exact apart 1 2 (hp1.trans hq2.symm)
        · have step := (walk 2).2
          rw [hq2] at step
          change q 3 ∈ [1, 5] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hq3 | hq3
          · exact apart 0 3 (hp0.trans hq3.symm)
          · exact apart 2 3 (hp2.trans hq3.symm)
        · exact apart 2 2 (hp2.trans hq2.symm)
      · have step := (walk 1).2
        rw [hq1] at step
        change q 2 ∈ [1, 5] at step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at step
        rcases step with hq2 | hq2
        · exact apart 0 2 (hp0.trans hq2.symm)
        · exact apart 2 2 (hp2.trans hq2.symm)

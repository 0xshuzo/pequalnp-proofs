import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26622 : let N : List (List ℕ) := [[1, 5], [2, 5], [3, 6], [0, 7], [1, 2, 3], [4, 6], [4, 7], [0, 1, 3, 4, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, walk, apart⟩
  have step := (walk 0).1
  rw [hp0] at step
  change p 1 ∈ [1, 5] at step
  simp only [List.mem_cons, List.not_mem_nil, or_false] at step
  rcases step with hp1 | hp1
  · have step := (walk 1).1
    rw [hp1] at step
    change p 2 ∈ [2, 5] at step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at step
    rcases step with hp2 | hp2
    · have step := (walk 0).2
      rw [hq0] at step
      change q 1 ∈ [1, 2, 3] at step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with hq1 | hq1 | hq1
      · exact apart 1 1 (hp1.trans hq1.symm)
      · exact apart 2 1 (hp2.trans hq1.symm)
      · have step := (walk 2).1
        rw [hp2] at step
        change p 3 ∈ [3, 6] at step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at step
        rcases step with hp3 | hp3
        · exact apart 3 1 (hp3.trans hq1.symm)
        · have step := (walk 3).1
          rw [hp3] at step
          change p 4 ∈ [4, 7] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hp4 | hp4
          · exact apart 4 0 (hp4.trans hq0.symm)
          · have step := (walk 1).2
            rw [hq1] at step
            change q 2 ∈ [0, 7] at step
            simp only [List.mem_cons, List.not_mem_nil, or_false] at step
            rcases step with hq2 | hq2
            · exact apart 0 2 (hp0.trans hq2.symm)
            · exact apart 4 2 (hp4.trans hq2.symm)
    · have step := (walk 2).1
      rw [hp2] at step
      change p 3 ∈ [4, 6] at step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with hp3 | hp3
      · exact apart 3 0 (hp3.trans hq0.symm)
      · have step := (walk 3).1
        rw [hp3] at step
        change p 4 ∈ [4, 7] at step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at step
        rcases step with hp4 | hp4
        · exact apart 4 0 (hp4.trans hq0.symm)
        · have step := (walk 0).2
          rw [hq0] at step
          change q 1 ∈ [1, 2, 3] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hq1 | hq1 | hq1
          · exact apart 1 1 (hp1.trans hq1.symm)
          · have step := (walk 1).2
            rw [hq1] at step
            change q 2 ∈ [3, 6] at step
            simp only [List.mem_cons, List.not_mem_nil, or_false] at step
            rcases step with hq2 | hq2
            · have step := (walk 2).2
              rw [hq2] at step
              change q 3 ∈ [0, 7] at step
              simp only [List.mem_cons, List.not_mem_nil, or_false] at step
              rcases step with hq3 | hq3
              · exact apart 0 3 (hp0.trans hq3.symm)
              · exact apart 4 3 (hp4.trans hq3.symm)
            · exact apart 3 2 (hp3.trans hq2.symm)
          · have step := (walk 1).2
            rw [hq1] at step
            change q 2 ∈ [0, 7] at step
            simp only [List.mem_cons, List.not_mem_nil, or_false] at step
            rcases step with hq2 | hq2
            · exact apart 0 2 (hp0.trans hq2.symm)
            · exact apart 4 2 (hp4.trans hq2.symm)
  · have step := (walk 1).1
    rw [hp1] at step
    change p 2 ∈ [4, 6] at step
    simp only [List.mem_cons, List.not_mem_nil, or_false] at step
    rcases step with hp2 | hp2
    · exact apart 2 0 (hp2.trans hq0.symm)
    · have step := (walk 2).1
      rw [hp2] at step
      change p 3 ∈ [4, 7] at step
      simp only [List.mem_cons, List.not_mem_nil, or_false] at step
      rcases step with hp3 | hp3
      · exact apart 3 0 (hp3.trans hq0.symm)
      · have step := (walk 0).2
        rw [hq0] at step
        change q 1 ∈ [1, 2, 3] at step
        simp only [List.mem_cons, List.not_mem_nil, or_false] at step
        rcases step with hq1 | hq1 | hq1
        · have step := (walk 1).2
          rw [hq1] at step
          change q 2 ∈ [2, 5] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hq2 | hq2
          · have step := (walk 2).2
            rw [hq2] at step
            change q 3 ∈ [3, 6] at step
            simp only [List.mem_cons, List.not_mem_nil, or_false] at step
            rcases step with hq3 | hq3
            · have step := (walk 3).2
              rw [hq3] at step
              change q 4 ∈ [0, 7] at step
              simp only [List.mem_cons, List.not_mem_nil, or_false] at step
              rcases step with hq4 | hq4
              · exact apart 0 4 (hp0.trans hq4.symm)
              · exact apart 3 4 (hp3.trans hq4.symm)
            · exact apart 2 3 (hp2.trans hq3.symm)
          · exact apart 1 2 (hp1.trans hq2.symm)
        · have step := (walk 1).2
          rw [hq1] at step
          change q 2 ∈ [3, 6] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hq2 | hq2
          · have step := (walk 2).2
            rw [hq2] at step
            change q 3 ∈ [0, 7] at step
            simp only [List.mem_cons, List.not_mem_nil, or_false] at step
            rcases step with hq3 | hq3
            · exact apart 0 3 (hp0.trans hq3.symm)
            · exact apart 3 3 (hp3.trans hq3.symm)
          · exact apart 2 2 (hp2.trans hq2.symm)
        · have step := (walk 1).2
          rw [hq1] at step
          change q 2 ∈ [0, 7] at step
          simp only [List.mem_cons, List.not_mem_nil, or_false] at step
          rcases step with hq2 | hq2
          · exact apart 0 2 (hp0.trans hq2.symm)
          · exact apart 3 2 (hp3.trans hq2.symm)

import PEqualNP.Defs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_26785 :
  let N : List (List ℕ) := [[2, 3], [2, 5, 7], [0, 3, 4, 6], [0, 1, 2], [0, 3], [0, 2, 6, 7], [0, 3, 4], [0, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, step, disjoint⟩
  have hp1 : p 1 ∈ [2, 5, 7] := by
    have arc := (step 0).1
    rw [hp0] at arc
    exact arc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
  rcases hp1 with hp1 | hp1 | hp1
  ·
    have hp2 : p 2 ∈ [0, 3, 4, 6] := by
      have arc := (step 1).1
      rw [hp1] at arc
      exact arc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases hp2 with hp2 | hp2 | hp2 | hp2
    ·
      have hp3 : p 3 ∈ [2, 3] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3
      ·
        have hq1 : q 1 ∈ [0, 3, 4] := by
          have arc := (step 0).2
          rw [hq0] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with hq1 | hq1 | hq1
        ·
          exact disjoint 2 1 (hp2.trans hq1.symm)
        ·
          have hq2 : q 2 ∈ [0, 1, 2] := by
            have arc := (step 1).2
            rw [hq1] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with hq2 | hq2 | hq2
          ·
            exact disjoint 2 2 (hp2.trans hq2.symm)
          ·
            exact disjoint 0 2 (hp0.trans hq2.symm)
          ·
            exact disjoint 1 2 (hp1.trans hq2.symm)
        ·
          have hq2 : q 2 ∈ [0, 3] := by
            have arc := (step 1).2
            rw [hq1] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with hq2 | hq2
          ·
            exact disjoint 2 2 (hp2.trans hq2.symm)
          ·
            have hq3 : q 3 ∈ [0, 1, 2] := by
              have arc := (step 2).2
              rw [hq2] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
            rcases hq3 with hq3 | hq3 | hq3
            ·
              exact disjoint 2 3 (hp2.trans hq3.symm)
            ·
              exact disjoint 0 3 (hp0.trans hq3.symm)
            ·
              exact disjoint 1 3 (hp1.trans hq3.symm)
      ·
        have hp4 : p 4 ∈ [0, 1, 2] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
    ·
      have hp3 : p 3 ∈ [0, 1, 2] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3 | hp3
      ·
        have hp4 : p 4 ∈ [2, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
      ·
        have hq1 : q 1 ∈ [0, 3, 4] := by
          have arc := (step 0).2
          rw [hq0] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with hq1 | hq1 | hq1
        ·
          have hq2 : q 2 ∈ [2, 3] := by
            have arc := (step 1).2
            rw [hq1] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with hq2 | hq2
          ·
            exact disjoint 1 2 (hp1.trans hq2.symm)
          ·
            exact disjoint 2 2 (hp2.trans hq2.symm)
        ·
          exact disjoint 2 1 (hp2.trans hq1.symm)
        ·
          have hq2 : q 2 ∈ [0, 3] := by
            have arc := (step 1).2
            rw [hq1] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with hq2 | hq2
          ·
            have hq3 : q 3 ∈ [2, 3] := by
              have arc := (step 2).2
              rw [hq2] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
            rcases hq3 with hq3 | hq3
            ·
              exact disjoint 1 3 (hp1.trans hq3.symm)
            ·
              exact disjoint 2 3 (hp2.trans hq3.symm)
          ·
            exact disjoint 2 2 (hp2.trans hq2.symm)
      ·
        have hq1 : q 1 ∈ [0, 3, 4] := by
          have arc := (step 0).2
          rw [hq0] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with hq1 | hq1 | hq1
        ·
          have hq2 : q 2 ∈ [2, 3] := by
            have arc := (step 1).2
            rw [hq1] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with hq2 | hq2
          ·
            exact disjoint 1 2 (hp1.trans hq2.symm)
          ·
            exact disjoint 2 2 (hp2.trans hq2.symm)
        ·
          exact disjoint 2 1 (hp2.trans hq1.symm)
        ·
          have hq2 : q 2 ∈ [0, 3] := by
            have arc := (step 1).2
            rw [hq1] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
          rcases hq2 with hq2 | hq2
          ·
            have hq3 : q 3 ∈ [2, 3] := by
              have arc := (step 2).2
              rw [hq2] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
            rcases hq3 with hq3 | hq3
            ·
              exact disjoint 1 3 (hp1.trans hq3.symm)
            ·
              exact disjoint 2 3 (hp2.trans hq3.symm)
          ·
            exact disjoint 2 2 (hp2.trans hq2.symm)
    ·
      have hp3 : p 3 ∈ [0, 3] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3
      ·
        have hp4 : p 4 ∈ [2, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 1, 2] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 0 2 (hp0.trans hq2.symm)
            ·
              exact disjoint 1 2 (hp1.trans hq2.symm)
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
      ·
        have hp4 : p 4 ∈ [0, 1, 2] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4
        ·
          have hp5 : p 5 ∈ [2, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            have hq2 : q 2 ∈ [2, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 1 2 (hp1.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            have hq2 : q 2 ∈ [2, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 1 2 (hp1.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
    ·
      exact disjoint 2 0 (hp2.trans hq0.symm)
  ·
    have hp2 : p 2 ∈ [0, 2, 6, 7] := by
      have arc := (step 1).1
      rw [hp1] at arc
      exact arc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases hp2 with hp2 | hp2 | hp2 | hp2
    ·
      have hp3 : p 3 ∈ [2, 3] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3
      ·
        have hp4 : p 4 ∈ [0, 3, 4, 6] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 1, 2] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 0 2 (hp0.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              have hq3 : q 3 ∈ [0, 1, 2] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3 | hq3
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
              ·
                exact disjoint 0 3 (hp0.trans hq3.symm)
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
        ·
          have hp5 : p 5 ∈ [0, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 1, 2] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 0 2 (hp0.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
        ·
          exact disjoint 4 0 (hp4.trans hq0.symm)
      ·
        have hp4 : p 4 ∈ [0, 1, 2] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hp5 : p 5 ∈ [0, 3, 4, 6] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hp6 : p 6 ∈ [0, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
          ·
            exact disjoint 5 0 (hp5.trans hq0.symm)
    ·
      have hp3 : p 3 ∈ [0, 3, 4, 6] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3 | hp3 | hp3
      ·
        have hp4 : p 4 ∈ [2, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 1, 2] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 0 2 (hp0.trans hq2.symm)
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              have hq3 : q 3 ∈ [0, 1, 2] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3 | hq3
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
              ·
                exact disjoint 0 3 (hp0.trans hq3.symm)
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
      ·
        have hp4 : p 4 ∈ [0, 1, 2] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4
        ·
          have hp5 : p 5 ∈ [2, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            have hq2 : q 2 ∈ [2, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              have hq3 : q 3 ∈ [2, 3] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            have hq2 : q 2 ∈ [2, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              have hq3 : q 3 ∈ [2, 3] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
      ·
        have hp4 : p 4 ∈ [0, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hp5 : p 5 ∈ [2, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 1, 2] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 0 2 (hp0.trans hq2.symm)
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hp6 : p 6 ∈ [2, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              have hq2 : q 2 ∈ [2, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              have hq2 : q 2 ∈ [2, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
      ·
        exact disjoint 3 0 (hp3.trans hq0.symm)
    ·
      exact disjoint 2 0 (hp2.trans hq0.symm)
    ·
      have hp3 : p 3 ∈ [0, 2] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3
      ·
        have hp4 : p 4 ∈ [2, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hp5 : p 5 ∈ [0, 3, 4, 6] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 1, 2] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 0 2 (hp0.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                have hq3 : q 3 ∈ [0, 1, 2] := by
                  have arc := (step 2).2
                  rw [hq2] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
                rcases hq3 with hq3 | hq3 | hq3
                ·
                  exact disjoint 3 3 (hp3.trans hq3.symm)
                ·
                  exact disjoint 0 3 (hp0.trans hq3.symm)
                ·
                  exact disjoint 4 3 (hp4.trans hq3.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
          ·
            have hp6 : p 6 ∈ [0, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 1, 2] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 0 2 (hp0.trans hq2.symm)
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
            ·
              have hp7 : p 7 ∈ [0, 1, 2] := by
                have arc := (step 6).1
                rw [hp6] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp7
              rcases hp7 with hp7 | hp7 | hp7
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 3 1 (hp3.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 3 1 (hp3.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 3 1 (hp3.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
          ·
            exact disjoint 5 0 (hp5.trans hq0.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hp6 : p 6 ∈ [0, 3, 4, 6] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              have hp7 : p 7 ∈ [0, 3] := by
                have arc := (step 6).1
                rw [hp6] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp7
              rcases hp7 with hp7 | hp7
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 3 1 (hp3.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 3 1 (hp3.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
            ·
              exact disjoint 6 0 (hp6.trans hq0.symm)
      ·
        have hp4 : p 4 ∈ [0, 3, 4, 6] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4 | hp4
        ·
          have hp5 : p 5 ∈ [2, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 1, 2] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 0 2 (hp0.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                have hq3 : q 3 ∈ [0, 1, 2] := by
                  have arc := (step 2).2
                  rw [hq2] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
                rcases hq3 with hq3 | hq3 | hq3
                ·
                  exact disjoint 4 3 (hp4.trans hq3.symm)
                ·
                  exact disjoint 0 3 (hp0.trans hq3.symm)
                ·
                  exact disjoint 3 3 (hp3.trans hq3.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hp6 : p 6 ∈ [2, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
                ·
                  exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              have hq2 : q 2 ∈ [2, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                have hq3 : q 3 ∈ [2, 3] := by
                  have arc := (step 2).2
                  rw [hq2] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
                rcases hq3 with hq3 | hq3
                ·
                  exact disjoint 3 3 (hp3.trans hq3.symm)
                ·
                  exact disjoint 4 3 (hp4.trans hq3.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              have hq2 : q 2 ∈ [2, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                have hq3 : q 3 ∈ [2, 3] := by
                  have arc := (step 2).2
                  rw [hq2] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
                rcases hq3 with hq3 | hq3
                ·
                  exact disjoint 3 3 (hp3.trans hq3.symm)
                ·
                  exact disjoint 4 3 (hp4.trans hq3.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
        ·
          have hp5 : p 5 ∈ [0, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hp6 : p 6 ∈ [2, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                have hq2 : q 2 ∈ [0, 1, 2] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2 | hq2
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
                ·
                  exact disjoint 0 2 (hp0.trans hq2.symm)
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hp7 : p 7 ∈ [0, 1, 2] := by
                have arc := (step 6).1
                rw [hp6] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp7
              rcases hp7 with hp7 | hp7 | hp7
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hp7 : p 7 ∈ [2, 3] := by
                have arc := (step 6).1
                rw [hp6] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp7
              rcases hp7 with hp7 | hp7
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                have hq1 : q 1 ∈ [0, 3, 4] := by
                  have arc := (step 0).2
                  rw [hq0] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with hq1 | hq1 | hq1
                ·
                  exact disjoint 6 1 (hp6.trans hq1.symm)
                ·
                  exact disjoint 5 1 (hp5.trans hq1.symm)
                ·
                  exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                have hq2 : q 2 ∈ [2, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                have hq2 : q 2 ∈ [2, 3] := by
                  have arc := (step 1).2
                  rw [hq1] at arc
                  exact arc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with hq2 | hq2
                ·
                  exact disjoint 3 2 (hp3.trans hq2.symm)
                ·
                  exact disjoint 5 2 (hp5.trans hq2.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
        ·
          exact disjoint 4 0 (hp4.trans hq0.symm)
  ·
    have hp2 : p 2 ∈ [0, 2] := by
      have arc := (step 1).1
      rw [hp1] at arc
      exact arc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases hp2 with hp2 | hp2
    ·
      have hp3 : p 3 ∈ [2, 3] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3
      ·
        have hp4 : p 4 ∈ [0, 3, 4, 6] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 1, 2] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 0 2 (hp0.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              have hq3 : q 3 ∈ [0, 1, 2] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3 | hq3
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
              ·
                exact disjoint 0 3 (hp0.trans hq3.symm)
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
        ·
          have hp5 : p 5 ∈ [0, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 1, 2] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 0 2 (hp0.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
        ·
          exact disjoint 4 0 (hp4.trans hq0.symm)
      ·
        have hp4 : p 4 ∈ [0, 1, 2] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 2 1 (hp2.trans hq1.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hp5 : p 5 ∈ [0, 3, 4, 6] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 2 1 (hp2.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hp6 : p 6 ∈ [0, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 2 1 (hp2.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
          ·
            exact disjoint 5 0 (hp5.trans hq0.symm)
    ·
      have hp3 : p 3 ∈ [0, 3, 4, 6] := by
        have arc := (step 2).1
        rw [hp2] at arc
        exact arc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp3
      rcases hp3 with hp3 | hp3 | hp3 | hp3
      ·
        have hp4 : p 4 ∈ [2, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 1, 2] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              exact disjoint 0 2 (hp0.trans hq2.symm)
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
            ·
              have hq3 : q 3 ∈ [0, 1, 2] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3 | hq3
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
              ·
                exact disjoint 0 3 (hp0.trans hq3.symm)
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
      ·
        have hp4 : p 4 ∈ [0, 1, 2] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4 | hp4
        ·
          have hp5 : p 5 ∈ [2, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            have hq2 : q 2 ∈ [2, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              have hq3 : q 3 ∈ [2, 3] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
        ·
          have hq1 : q 1 ∈ [0, 3, 4] := by
            have arc := (step 0).2
            rw [hq0] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
          rcases hq1 with hq1 | hq1 | hq1
          ·
            have hq2 : q 2 ∈ [2, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
          ·
            exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq2 : q 2 ∈ [0, 3] := by
              have arc := (step 1).2
              rw [hq1] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with hq2 | hq2
            ·
              have hq3 : q 3 ∈ [2, 3] := by
                have arc := (step 2).2
                rw [hq2] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3
              rcases hq3 with hq3 | hq3
              ·
                exact disjoint 2 3 (hp2.trans hq3.symm)
              ·
                exact disjoint 3 3 (hp3.trans hq3.symm)
            ·
              exact disjoint 3 2 (hp3.trans hq2.symm)
      ·
        have hp4 : p 4 ∈ [0, 3] := by
          have arc := (step 3).1
          rw [hp3] at arc
          exact arc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp4
        rcases hp4 with hp4 | hp4
        ·
          have hp5 : p 5 ∈ [2, 3] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              have hq2 : q 2 ∈ [0, 1, 2] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2 | hq2
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
              ·
                exact disjoint 0 2 (hp0.trans hq2.symm)
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hp6 : p 6 ∈ [0, 1, 2] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
        ·
          have hp5 : p 5 ∈ [0, 1, 2] := by
            have arc := (step 4).1
            rw [hp4] at arc
            exact arc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp5
          rcases hp5 with hp5 | hp5 | hp5
          ·
            have hp6 : p 6 ∈ [2, 3] := by
              have arc := (step 5).1
              rw [hp5] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp6
            rcases hp6 with hp6 | hp6
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
            ·
              have hq1 : q 1 ∈ [0, 3, 4] := by
                have arc := (step 0).2
                rw [hq0] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
              rcases hq1 with hq1 | hq1 | hq1
              ·
                exact disjoint 5 1 (hp5.trans hq1.symm)
              ·
                exact disjoint 4 1 (hp4.trans hq1.symm)
              ·
                exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              have hq2 : q 2 ∈ [2, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
          ·
            have hq1 : q 1 ∈ [0, 3, 4] := by
              have arc := (step 0).2
              rw [hq0] at arc
              exact arc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with hq1 | hq1 | hq1
            ·
              have hq2 : q 2 ∈ [2, 3] := by
                have arc := (step 1).2
                rw [hq1] at arc
                exact arc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
              rcases hq2 with hq2 | hq2
              ·
                exact disjoint 2 2 (hp2.trans hq2.symm)
              ·
                exact disjoint 4 2 (hp4.trans hq2.symm)
            ·
              exact disjoint 4 1 (hp4.trans hq1.symm)
            ·
              exact disjoint 3 1 (hp3.trans hq1.symm)
      ·
        exact disjoint 3 0 (hp3.trans hq0.symm)

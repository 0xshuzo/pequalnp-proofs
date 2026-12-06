import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 20000000 in
theorem PEqualNP.Outside.L_lib_27081 : let N : List (List ℕ) := [[1, 5], [3, 5], [1, 3, 4], [4, 5, 6], [0, 6, 7], [2, 6], [2, 4, 7], [0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 7]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hne⟩
  obtain ⟨a0, b0⟩ := hstep 0
  obtain ⟨a1, b1⟩ := hstep 1
  obtain ⟨a2, b2⟩ := hstep 2
  obtain ⟨a3, b3⟩ := hstep 3
  obtain ⟨a4, b4⟩ := hstep 4
  have n0_0 := hne 0 0; have n0_1 := hne 0 1; have n0_2 := hne 0 2; have n0_3 := hne 0 3; have n0_4 := hne 0 4; have n0_5 := hne 0 5
  have n1_0 := hne 1 0; have n1_1 := hne 1 1; have n1_2 := hne 1 2; have n1_3 := hne 1 3; have n1_4 := hne 1 4; have n1_5 := hne 1 5
  have n2_0 := hne 2 0; have n2_1 := hne 2 1; have n2_2 := hne 2 2; have n2_3 := hne 2 3; have n2_4 := hne 2 4; have n2_5 := hne 2 5
  have n3_0 := hne 3 0; have n3_1 := hne 3 1; have n3_2 := hne 3 2; have n3_3 := hne 3 3; have n3_4 := hne 3 4; have n3_5 := hne 3 5
  have n4_0 := hne 4 0; have n4_1 := hne 4 1; have n4_2 := hne 4 2; have n4_3 := hne 4 3; have n4_4 := hne 4 4; have n4_5 := hne 4 5
  have n5_0 := hne 5 0; have n5_1 := hne 5 1; have n5_2 := hne 5 2; have n5_3 := hne 5 3; have n5_4 := hne 5 4; have n5_5 := hne 5 5
  clear hne hstep
  generalize p 0 = x0 at *
  generalize p 1 = x1 at *
  generalize p 2 = x2 at *
  generalize p 3 = x3 at *
  generalize p 4 = x4 at *
  generalize p 5 = x5 at *
  generalize q 0 = y0 at *
  generalize q 1 = y1 at *
  generalize q 2 = y2 at *
  generalize q 3 = y3 at *
  generalize q 4 = y4 at *
  generalize q 5 = y5 at *
  subst hp0
  subst hq0
  simp [N] at a0
  rcases a0 with rfl | rfl
  · simp [N] at b0
    rcases b0 with rfl | rfl | rfl
    · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · simp [N] at a2
          rcases a2 with rfl | rfl
          · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl
            · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
        · omega
        · simp [N] at a2
          rcases a2 with rfl | rfl
          · omega
          · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · omega
        · simp [N] at a2
          rcases a2 with rfl | rfl | rfl
          · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · omega
          · omega
        · simp [N] at a2
          rcases a2 with rfl | rfl | rfl
          · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl
                · omega
                · omega
                · simp [N] at a4
                  rcases a4 with rfl | rfl | rfl
                  · omega
                  · omega
                  · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl
                · omega
                · omega
                · simp [N] at a4
                  rcases a4 with rfl | rfl | rfl
                  · omega
                  · omega
                  · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl
              · omega
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · omega
                · omega
                · simp [N] at a4
                  rcases a4 with rfl | rfl | rfl
                  · omega
                  · omega
                  · omega
                · omega
                · simp [N] at a4
                  rcases a4 with rfl | rfl | rfl
                  · omega
                  · omega
                  · omega
                · omega
                · omega
                · simp [N] at a4
                  rcases a4 with rfl | rfl | rfl
                  · omega
                  · omega
                  · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · omega
        · simp [N] at a2
          rcases a2 with rfl | rfl
          · omega
          · omega
        · simp [N] at a2
          rcases a2 with rfl | rfl
          · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
            · omega
            · omega
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl
              · omega
              · omega
              · omega
  · simp [N] at b0
    rcases b0 with rfl | rfl | rfl
    · simp [N] at a1
      rcases a1 with rfl | rfl
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl
        · simp [N] at a2
          rcases a2 with rfl | rfl | rfl
          · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl
            · omega
            · omega
            · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl
            · simp [N] at a3
              rcases a3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl
                · omega
                · omega
                · omega
              · omega
              · omega
              · omega
              · omega
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl
                · omega
                · omega
                · omega
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl
                · omega
                · omega
                · omega
              · simp [N] at b3
                rcases b3 with rfl | rfl | rfl
                · omega
                · omega
                · omega
            · omega
            · omega
        · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · simp [N] at a2
          rcases a2 with rfl | rfl | rfl
          · omega
          · omega
          · simp [N] at b2
            rcases b2 with rfl | rfl | rfl
            · omega
            · omega
            · omega
        · omega
        · omega
    · simp [N] at a1
      rcases a1 with rfl | rfl
      · omega
      · simp [N] at b1
        rcases b1 with rfl | rfl | rfl
        · omega
        · omega
        · simp [N] at a2
          rcases a2 with rfl | rfl | rfl
          · omega
          · omega
          · omega

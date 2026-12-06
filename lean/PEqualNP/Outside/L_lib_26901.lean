import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26901 : (let N : List (List ℕ) := [[1, 2, 7], [2, 3], [1, 3, 5], [0, 1, 2, 4, 5, 6, 7], [1, 2, 7], [1, 3], [0, 1, 2, 3, 4, 5, 7], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hne⟩
  obtain ⟨a0, b0⟩ := hstep 0
  obtain ⟨a1, b1⟩ := hstep 1
  obtain ⟨a2, b2⟩ := hstep 2
  obtain ⟨a3, b3⟩ := hstep 3
  have n00 := hne 0 0; have n01 := hne 0 1; have n02 := hne 0 2; have n03 := hne 0 3; have n04 := hne 0 4
  have n10 := hne 1 0; have n11 := hne 1 1; have n12 := hne 1 2; have n13 := hne 1 3; have n14 := hne 1 4
  have n20 := hne 2 0; have n21 := hne 2 1; have n22 := hne 2 2; have n23 := hne 2 3; have n24 := hne 2 4
  have n30 := hne 3 0; have n31 := hne 3 1; have n32 := hne 3 2; have n33 := hne 3 3; have n34 := hne 3 4
  have n40 := hne 4 0; have n41 := hne 4 1; have n42 := hne 4 2; have n43 := hne 4 3; have n44 := hne 4 4
  clear hne hstep
  rw [hp0] at a0 n00 n01 n02 n03 n04
  rw [hq0] at b0 n10 n20 n30 n40
  generalize p 1 = x1 at *
  generalize q 1 = y1 at *
  generalize p 2 = x2 at *
  generalize q 2 = y2 at *
  generalize p 3 = x3 at *
  generalize q 3 = y3 at *
  generalize p 4 = x4 at *
  generalize q 4 = y4 at *
  all_goals simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at a0 b0
  all_goals (rcases a0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases b0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega))
  all_goals simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at a1 b1
  all_goals (rcases a1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases b1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega))
  all_goals simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at a2 b2
  all_goals (rcases a2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases b2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega))
  all_goals simp only [N, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at a3 b3
  all_goals (rcases a3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases b3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try omega))

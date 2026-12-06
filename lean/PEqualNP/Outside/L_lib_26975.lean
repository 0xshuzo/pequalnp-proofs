import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26975_aux

set_option maxHeartbeats 0 in
theorem fin_fact : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
    ((a0) &&
    (b2) &&
    ((a0 && b0) == false) &&
    ((a1 && b1) == false) &&
    ((a2 && b2) == false) &&
    ((a3 && b3) == false) &&
    ((a4 && b4) == false) &&
    ((a5 && b5) == false) &&
    ((a6 && b6) == false) &&
    ((a7 && b7) == false) &&
    ((a8 && b8) == false) &&
    ((a9 && b9) == false) &&
    ((a10 && b10) == false) &&
    ((a11 && b11) == false) &&
    ((!a0 || a1 || a7)) &&
    ((!a1 || a3 || a7 || a8)) &&
    ((!a2 || a1 || a4)) &&
    ((!a3 || a4 || a8 || a9)) &&
    ((!a4 || a5 || a9 || a10)) &&
    ((!a5 || a6 || a10 || a11)) &&
    ((!a6 || a0 || a11)) &&
    ((!a7 || a2 || a8)) &&
    ((!a8 || a2 || a9)) &&
    ((!a9 || a2 || a10)) &&
    ((!a10 || a2 || a11)) &&
    ((!a11 || a0 || a2)) &&
    ((!b0 || b1 || b7)) &&
    ((!b1 || b3 || b7 || b8)) &&
    ((!b2 || b1 || b4)) &&
    ((!b3 || b4 || b8 || b9)) &&
    ((!b4 || b5 || b9 || b10)) &&
    ((!b5 || b6 || b10 || b11)) &&
    ((!b6 || b0 || b11)) &&
    ((!b7 || b2 || b8)) &&
    ((!b8 || b2 || b9)) &&
    ((!b9 || b2 || b10)) &&
    ((!b10 || b2 || b11)) &&
    ((!b11 || b0 || b2))) = false := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  cases a0
  simp
  cases b2
  simp
  cases b0
  cases a2
  cases a8
  cases a7
  cases a1
  simp
  cases b1
  cases a3
  simp
  cases b3
  cases b4
  simp
  cases a4
  cases a9
  simp
  cases b9
  cases a10
  simp
  cases b10
  cases a11
  simp
  cases b11
  cases b5
  simp
  cases a5
  cases b6
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  cases b8
  cases a9
  simp
  cases b9
  cases a10
  simp
  cases b10
  cases a11
  simp
  cases b11
  cases b6
  cases b5
  cases b4
  cases b1
  simp
  cases a1
  cases a7
  simp
  cases b7
  cases b3
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp
  simp

end PEqualNP.Outside.L_lib_26975_aux

theorem PEqualNP.Outside.L_lib_26975 : (
  let N : List (List ℕ) := [[1, 7], [3, 7, 8], [1, 4], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [2, 8], [2, 9], [2, 10], [2, 11], [0, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have cp0 : (!decide (∃ i, p i = 0) || decide (∃ i, p i = 1) || decide (∃ i, p i = 7)) = true := by
    by_cases h : ∃ i, p i = 0
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq0 : (!decide (∃ i, q i = 0) || decide (∃ i, q i = 1) || decide (∃ i, q i = 7)) = true := by
    by_cases h : ∃ i, q i = 0
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp1 : (!decide (∃ i, p i = 1) || decide (∃ i, p i = 3) || decide (∃ i, p i = 7) || decide (∃ i, p i = 8)) = true := by
    by_cases h : ∃ i, p i = 1
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq1 : (!decide (∃ i, q i = 1) || decide (∃ i, q i = 3) || decide (∃ i, q i = 7) || decide (∃ i, q i = 8)) = true := by
    by_cases h : ∃ i, q i = 1
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp2 : (!decide (∃ i, p i = 2) || decide (∃ i, p i = 1) || decide (∃ i, p i = 4)) = true := by
    by_cases h : ∃ i, p i = 2
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq2 : (!decide (∃ i, q i = 2) || decide (∃ i, q i = 1) || decide (∃ i, q i = 4)) = true := by
    by_cases h : ∃ i, q i = 2
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp3 : (!decide (∃ i, p i = 3) || decide (∃ i, p i = 4) || decide (∃ i, p i = 8) || decide (∃ i, p i = 9)) = true := by
    by_cases h : ∃ i, p i = 3
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq3 : (!decide (∃ i, q i = 3) || decide (∃ i, q i = 4) || decide (∃ i, q i = 8) || decide (∃ i, q i = 9)) = true := by
    by_cases h : ∃ i, q i = 3
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp4 : (!decide (∃ i, p i = 4) || decide (∃ i, p i = 5) || decide (∃ i, p i = 9) || decide (∃ i, p i = 10)) = true := by
    by_cases h : ∃ i, p i = 4
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq4 : (!decide (∃ i, q i = 4) || decide (∃ i, q i = 5) || decide (∃ i, q i = 9) || decide (∃ i, q i = 10)) = true := by
    by_cases h : ∃ i, q i = 4
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp5 : (!decide (∃ i, p i = 5) || decide (∃ i, p i = 6) || decide (∃ i, p i = 10) || decide (∃ i, p i = 11)) = true := by
    by_cases h : ∃ i, p i = 5
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq5 : (!decide (∃ i, q i = 5) || decide (∃ i, q i = 6) || decide (∃ i, q i = 10) || decide (∃ i, q i = 11)) = true := by
    by_cases h : ∃ i, q i = 5
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm | hm
      · exact Or.inl (Or.inl (Or.inr ⟨_, hm⟩))
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp6 : (!decide (∃ i, p i = 6) || decide (∃ i, p i = 0) || decide (∃ i, p i = 11)) = true := by
    by_cases h : ∃ i, p i = 6
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq6 : (!decide (∃ i, q i = 6) || decide (∃ i, q i = 0) || decide (∃ i, q i = 11)) = true := by
    by_cases h : ∃ i, q i = 6
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp7 : (!decide (∃ i, p i = 7) || decide (∃ i, p i = 2) || decide (∃ i, p i = 8)) = true := by
    by_cases h : ∃ i, p i = 7
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq7 : (!decide (∃ i, q i = 7) || decide (∃ i, q i = 2) || decide (∃ i, q i = 8)) = true := by
    by_cases h : ∃ i, q i = 7
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp8 : (!decide (∃ i, p i = 8) || decide (∃ i, p i = 2) || decide (∃ i, p i = 9)) = true := by
    by_cases h : ∃ i, p i = 8
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq8 : (!decide (∃ i, q i = 8) || decide (∃ i, q i = 2) || decide (∃ i, q i = 9)) = true := by
    by_cases h : ∃ i, q i = 8
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp9 : (!decide (∃ i, p i = 9) || decide (∃ i, p i = 2) || decide (∃ i, p i = 10)) = true := by
    by_cases h : ∃ i, p i = 9
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq9 : (!decide (∃ i, q i = 9) || decide (∃ i, q i = 2) || decide (∃ i, q i = 10)) = true := by
    by_cases h : ∃ i, q i = 9
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp10 : (!decide (∃ i, p i = 10) || decide (∃ i, p i = 2) || decide (∃ i, p i = 11)) = true := by
    by_cases h : ∃ i, p i = 10
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq10 : (!decide (∃ i, q i = 10) || decide (∃ i, q i = 2) || decide (∃ i, q i = 11)) = true := by
    by_cases h : ∃ i, q i = 10
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp11 : (!decide (∃ i, p i = 11) || decide (∃ i, p i = 0) || decide (∃ i, p i = 2)) = true := by
    by_cases h : ∃ i, p i = 11
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq11 : (!decide (∃ i, q i = 11) || decide (∃ i, q i = 0) || decide (∃ i, q i = 2)) = true := by
    by_cases h : ∃ i, q i = 11
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have dj0 : (decide (∃ i, p i = 0) && decide (∃ i, q i = 0)) = false := by
    by_cases h1 : ∃ i, p i = 0
    · by_cases h2 : ∃ i, q i = 0
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj1 : (decide (∃ i, p i = 1) && decide (∃ i, q i = 1)) = false := by
    by_cases h1 : ∃ i, p i = 1
    · by_cases h2 : ∃ i, q i = 1
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj2 : (decide (∃ i, p i = 2) && decide (∃ i, q i = 2)) = false := by
    by_cases h1 : ∃ i, p i = 2
    · by_cases h2 : ∃ i, q i = 2
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj3 : (decide (∃ i, p i = 3) && decide (∃ i, q i = 3)) = false := by
    by_cases h1 : ∃ i, p i = 3
    · by_cases h2 : ∃ i, q i = 3
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj4 : (decide (∃ i, p i = 4) && decide (∃ i, q i = 4)) = false := by
    by_cases h1 : ∃ i, p i = 4
    · by_cases h2 : ∃ i, q i = 4
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj5 : (decide (∃ i, p i = 5) && decide (∃ i, q i = 5)) = false := by
    by_cases h1 : ∃ i, p i = 5
    · by_cases h2 : ∃ i, q i = 5
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj6 : (decide (∃ i, p i = 6) && decide (∃ i, q i = 6)) = false := by
    by_cases h1 : ∃ i, p i = 6
    · by_cases h2 : ∃ i, q i = 6
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj7 : (decide (∃ i, p i = 7) && decide (∃ i, q i = 7)) = false := by
    by_cases h1 : ∃ i, p i = 7
    · by_cases h2 : ∃ i, q i = 7
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj8 : (decide (∃ i, p i = 8) && decide (∃ i, q i = 8)) = false := by
    by_cases h1 : ∃ i, p i = 8
    · by_cases h2 : ∃ i, q i = 8
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj9 : (decide (∃ i, p i = 9) && decide (∃ i, q i = 9)) = false := by
    by_cases h1 : ∃ i, p i = 9
    · by_cases h2 : ∃ i, q i = 9
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj10 : (decide (∃ i, p i = 10) && decide (∃ i, q i = 10)) = false := by
    by_cases h1 : ∃ i, p i = 10
    · by_cases h2 : ∃ i, q i = 10
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have dj11 : (decide (∃ i, p i = 11) && decide (∃ i, q i = 11)) = false := by
    by_cases h1 : ∃ i, p i = 11
    · by_cases h2 : ∃ i, q i = 11
      · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact absurd (hi.trans hj.symm) (hdisj i j)
      · simp [h2]
    · simp [h1]
  have h0 : decide (∃ i, p i = 0) = true := by simp only [decide_eq_true_eq]; exact ⟨0, hp0⟩
  have h1 : decide (∃ i, q i = 2) = true := by simp only [decide_eq_true_eq]; exact ⟨0, hq0⟩
  have hf := PEqualNP.Outside.L_lib_26975_aux.fin_fact (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ i, p i = 8)) (decide (∃ i, p i = 9)) (decide (∃ i, p i = 10)) (decide (∃ i, p i = 11)) (decide (∃ i, q i = 0)) (decide (∃ i, q i = 1)) (decide (∃ i, q i = 2)) (decide (∃ i, q i = 3)) (decide (∃ i, q i = 4)) (decide (∃ i, q i = 5)) (decide (∃ i, q i = 6)) (decide (∃ i, q i = 7)) (decide (∃ i, q i = 8)) (decide (∃ i, q i = 9)) (decide (∃ i, q i = 10)) (decide (∃ i, q i = 11))
  rw [dj0, dj1, dj2, dj3, dj4, dj5, dj6, dj7, dj8, dj9, dj10, dj11, cp0, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, cp9, cp10, cp11, cq0, cq1, cq2, cq3, cq4, cq5, cq6, cq7, cq8, cq9, cq10, cq11, h0, h1] at hf
  simp at hf

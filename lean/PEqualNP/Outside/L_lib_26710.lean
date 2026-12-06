import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26710_aux

theorem fin_fact : ∀ a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool,
    ((a4) &&
    (b6) &&
    ((a0 && b0) == false) &&
    ((a1 && b1) == false) &&
    ((a2 && b2) == false) &&
    ((a3 && b3) == false) &&
    ((a4 && b4) == false) &&
    ((a5 && b5) == false) &&
    ((a6 && b6) == false) &&
    ((!a0 || a1 || a2 || a3)) &&
    ((!a1 || a0 || a2 || a5)) &&
    ((!a2 || a0 || a1 || a6)) &&
    ((!a3 || a1 || a4)) &&
    ((!a4 || a1 || a2)) &&
    ((!a5 || a0 || a2)) &&
    ((!a6 || a0 || a1)) &&
    ((!b0 || b1 || b2 || b3)) &&
    ((!b1 || b0 || b2 || b5)) &&
    ((!b2 || b0 || b1 || b6)) &&
    ((!b3 || b1 || b4)) &&
    ((!b4 || b1 || b2)) &&
    ((!b5 || b0 || b2)) &&
    ((!b6 || b0 || b1))) = false := by
  decide

end PEqualNP.Outside.L_lib_26710_aux

theorem PEqualNP.Outside.L_lib_26710 : (
  let N : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1, 6], [1, 4], [1, 2], [0, 2], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have cp0 : (!decide (∃ i, p i = 0) || decide (∃ i, p i = 1) || decide (∃ i, p i = 2) || decide (∃ i, p i = 3)) = true := by
    by_cases h : ∃ i, p i = 0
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
  have cq0 : (!decide (∃ i, q i = 0) || decide (∃ i, q i = 1) || decide (∃ i, q i = 2) || decide (∃ i, q i = 3)) = true := by
    by_cases h : ∃ i, q i = 0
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
  have cp1 : (!decide (∃ i, p i = 1) || decide (∃ i, p i = 0) || decide (∃ i, p i = 2) || decide (∃ i, p i = 5)) = true := by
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
  have cq1 : (!decide (∃ i, q i = 1) || decide (∃ i, q i = 0) || decide (∃ i, q i = 2) || decide (∃ i, q i = 5)) = true := by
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
  have cp2 : (!decide (∃ i, p i = 2) || decide (∃ i, p i = 0) || decide (∃ i, p i = 1) || decide (∃ i, p i = 6)) = true := by
    by_cases h : ∃ i, p i = 2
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
  have cq2 : (!decide (∃ i, q i = 2) || decide (∃ i, q i = 0) || decide (∃ i, q i = 1) || decide (∃ i, q i = 6)) = true := by
    by_cases h : ∃ i, q i = 2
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
  have cp3 : (!decide (∃ i, p i = 3) || decide (∃ i, p i = 1) || decide (∃ i, p i = 4)) = true := by
    by_cases h : ∃ i, p i = 3
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq3 : (!decide (∃ i, q i = 3) || decide (∃ i, q i = 1) || decide (∃ i, q i = 4)) = true := by
    by_cases h : ∃ i, q i = 3
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp4 : (!decide (∃ i, p i = 4) || decide (∃ i, p i = 1) || decide (∃ i, p i = 2)) = true := by
    by_cases h : ∃ i, p i = 4
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq4 : (!decide (∃ i, q i = 4) || decide (∃ i, q i = 1) || decide (∃ i, q i = 2)) = true := by
    by_cases h : ∃ i, q i = 4
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp5 : (!decide (∃ i, p i = 5) || decide (∃ i, p i = 0) || decide (∃ i, p i = 2)) = true := by
    by_cases h : ∃ i, p i = 5
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).1
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cq5 : (!decide (∃ i, q i = 5) || decide (∃ i, q i = 0) || decide (∃ i, q i = 2)) = true := by
    by_cases h : ∃ i, q i = 5
    · obtain ⟨i, hi⟩ := h
      have hm := (hstep i).2
      rw [hi] at hm
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      rcases hm with hm | hm
      · exact Or.inl (Or.inr ⟨_, hm⟩)
      · exact Or.inr ⟨_, hm⟩
    · simp [h]
  have cp6 : (!decide (∃ i, p i = 6) || decide (∃ i, p i = 0) || decide (∃ i, p i = 1)) = true := by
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
  have cq6 : (!decide (∃ i, q i = 6) || decide (∃ i, q i = 0) || decide (∃ i, q i = 1)) = true := by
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
  have h0 : decide (∃ i, p i = 4) = true := by simp only [decide_eq_true_eq]; exact ⟨0, hp0⟩
  have h1 : decide (∃ i, q i = 6) = true := by simp only [decide_eq_true_eq]; exact ⟨0, hq0⟩
  have hf := PEqualNP.Outside.L_lib_26710_aux.fin_fact (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, q i = 0)) (decide (∃ i, q i = 1)) (decide (∃ i, q i = 2)) (decide (∃ i, q i = 3)) (decide (∃ i, q i = 4)) (decide (∃ i, q i = 5)) (decide (∃ i, q i = 6))
  rw [dj0, dj1, dj2, dj3, dj4, dj5, dj6, cp0, cp1, cp2, cp3, cp4, cp5, cp6, cq0, cq1, cq2, cq3, cq4, cq5, cq6, h0, h1] at hf
  simp at hf

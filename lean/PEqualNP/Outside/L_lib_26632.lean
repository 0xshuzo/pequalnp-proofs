import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26632_aux

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem key : ∀ s0 s1 s2 s3 s4 s5 s6 s7 t0 t1 t2 t3 t4 t5 t6 t7 : Bool,
    s1 = true →
    t4 = true →
    (s0 = true → t0 = true → False) →
    (s1 = true → t1 = true → False) →
    (s2 = true → t2 = true → False) →
    (s3 = true → t3 = true → False) →
    (s4 = true → t4 = true → False) →
    (s5 = true → t5 = true → False) →
    (s6 = true → t6 = true → False) →
    (s7 = true → t7 = true → False) →
    (s0 = true → s2 = true ∨ s5 = true) →
    (s1 = true → s0 = true ∨ s5 = true) →
    (s2 = true → s3 = true ∨ s6 = true) →
    (s3 = true → s1 = true ∨ s7 = true) →
    (s4 = true → s0 = true ∨ s2 = true ∨ s3 = true) →
    (s5 = true → s4 = true ∨ s6 = true) →
    (s6 = true → s4 = true ∨ s7 = true) →
    (s7 = true → s0 = true ∨ s1 = true ∨ s4 = true ∨ s5 = true) →
    (t0 = true → t2 = true ∨ t5 = true) →
    (t1 = true → t0 = true ∨ t5 = true) →
    (t2 = true → t3 = true ∨ t6 = true) →
    (t3 = true → t1 = true ∨ t7 = true) →
    (t4 = true → t0 = true ∨ t2 = true ∨ t3 = true) →
    (t5 = true → t4 = true ∨ t6 = true) →
    (t6 = true → t4 = true ∨ t7 = true) →
    (t7 = true → t0 = true ∨ t1 = true ∨ t4 = true ∨ t5 = true) → False := by decide

end PEqualNP.Outside.L_lib_26632_aux

theorem PEqualNP.Outside.L_lib_26632 : (let N : List (List ℕ) := [[2, 5], [0, 5], [3, 6], [1, 7], [0, 2, 3], [4, 6], [4, 7], [0, 1, 4, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hd⟩
  classical
  have hp : ∀ i, p (i + 1) ∈ N.getD (p i) [] := fun i => (hstep i).1
  have hq : ∀ i, q (i + 1) ∈ N.getD (q i) [] := fun i => (hstep i).2
  refine PEqualNP.Outside.L_lib_26632_aux.key (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ j, q j = 0)) (decide (∃ j, q j = 1)) (decide (∃ j, q j = 2)) (decide (∃ j, q j = 3)) (decide (∃ j, q j = 4)) (decide (∃ j, q j = 5)) (decide (∃ j, q j = 6)) (decide (∃ j, q j = 7)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [decide_eq_true_eq]; exact ⟨0, hp0⟩
  · simp only [decide_eq_true_eq]; exact ⟨0, hq0⟩
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([2, 5] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([0, 5] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([3, 6] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([1, 7] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([0, 2, 3] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([4, 6] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([4, 7] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([0, 1, 4, 5] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨_, h⟩)))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([2, 5] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([0, 5] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([3, 6] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([1, 7] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([0, 2, 3] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([4, 6] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([4, 7] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([0, 1, 4, 5] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
    · exact Or.inr (Or.inr (Or.inr (⟨_, h⟩)))

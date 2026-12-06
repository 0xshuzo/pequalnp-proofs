import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26991 : let N : List (List ℕ) := [[3, 6], [0, 6], [0, 5], [4, 7], [5, 8], [1, 9], [2, 7], [2, 8], [2, 9], [1, 2]]
¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hav⟩
  have hs : ∀ i, p (i + 1) ∈ N.getD (p i) [] := fun i => (hstep i).1
  have ht : ∀ i, q (i + 1) ∈ N.getD (q i) [] := fun i => (hstep i).2
  have np : ∀ i j v, q j = v → p i ≠ v := fun i j v h e => hav i j (e.trans h.symm)
  have nq : ∀ i j v, p i = v → q j ≠ v := fun i j v h e => hav i j (h.trans e.symm)
  have q1 : q 1 = 0 ∨ q 1 = 5 := by
    have h := ht 0
    rw [hq0] at h
    simpa [N] using h
  rcases q1 with h1 | h1
  · have p1 : p 1 = 6 := by
      have h := hs 0
      rw [hp0] at h
      simp [N] at h
      exact h.resolve_left (np 1 1 0 h1)
    have p2 : p 2 = 7 := by
      have h := hs 1
      rw [p1] at h
      simp [N] at h
      exact h.resolve_left (np 2 0 2 hq0)
    have p3 : p 3 = 8 := by
      have h := hs 2
      rw [p2] at h
      simp [N] at h
      exact h.resolve_left (np 3 0 2 hq0)
    have p4 : p 4 = 9 := by
      have h := hs 3
      rw [p3] at h
      simp [N] at h
      exact h.resolve_left (np 4 0 2 hq0)
    have q2 : q 2 = 3 := by
      have h := ht 1
      rw [h1] at h
      simp [N] at h
      exact h.resolve_right (nq 1 2 6 p1)
    have q3 : q 3 = 4 := by
      have h := ht 2
      rw [q2] at h
      simp [N] at h
      exact h.resolve_right (nq 2 3 7 p2)
    have q4 : q 4 = 5 := by
      have h := ht 3
      rw [q3] at h
      simp [N] at h
      exact h.resolve_right (nq 3 4 8 p3)
    have h := ht 4
    rw [q4] at h
    simp [N] at h
    rcases h with h | h
    · exact nq 0 5 1 hp0 h
    · exact nq 4 5 9 p4 h
  · have q2 : q 2 = 9 := by
      have h := ht 1
      rw [h1] at h
      simp [N] at h
      exact h.resolve_left (nq 0 2 1 hp0)
    have n2 : ∀ i, p i ≠ 2 := fun i => np i 0 2 hq0
    have n5 : ∀ i, p i ≠ 5 := fun i => np i 1 5 h1
    have n9 : ∀ i, p i ≠ 9 := fun i => np i 2 9 q2
    have e8 : ∀ i, p i = 8 → False := by
      intro i hi
      have h := hs i
      rw [hi] at h
      simp [N] at h
      rcases h with h | h
      · exact n2 _ h
      · exact n9 _ h
    have e7 : ∀ i, p i = 7 → False := by
      intro i hi
      have h := hs i
      rw [hi] at h
      simp [N] at h
      rcases h with h | h
      · exact n2 _ h
      · exact e8 _ h
    have e4 : ∀ i, p i = 4 → False := by
      intro i hi
      have h := hs i
      rw [hi] at h
      simp [N] at h
      rcases h with h | h
      · exact n5 _ h
      · exact e8 _ h
    have e3 : ∀ i, p i = 3 → False := by
      intro i hi
      have h := hs i
      rw [hi] at h
      simp [N] at h
      rcases h with h | h
      · exact e4 _ h
      · exact e7 _ h
    have e6 : ∀ i, p i = 6 → False := by
      intro i hi
      have h := hs i
      rw [hi] at h
      simp [N] at h
      rcases h with h | h
      · exact n2 _ h
      · exact e7 _ h
    have e0 : ∀ i, p i = 0 → False := by
      intro i hi
      have h := hs i
      rw [hi] at h
      simp [N] at h
      rcases h with h | h
      · exact e3 _ h
      · exact e6 _ h
    have h := hs 0
    rw [hp0] at h
    simp [N] at h
    rcases h with h | h
    · exact e0 _ h
    · exact e6 _ h

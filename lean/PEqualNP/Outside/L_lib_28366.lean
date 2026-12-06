import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28366 : (
  let N : List (List ℕ) := [[1, 5], [2, 3], [3, 4], [4, 6], [6, 7], [1, 2], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 5]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hne⟩
  have hp1 : p 1 = 1 := by
    have h : p 1 ∈ N.getD (p 0) [] := (hstep 0).1
    have h2 := hne 1 0
    rw [hp0] at h
    simp [N] at h
    rw [hq0] at h2
    omega
  have hq1 : q 1 = 2 := by
    have h : q 1 ∈ N.getD (q 0) [] := (hstep 0).2
    have h2 := hne 1 1
    rw [hq0] at h
    simp [N] at h
    rw [hp1] at h2
    omega
  have hp2 : p 2 = 3 := by
    have h : p 2 ∈ N.getD (p 1) [] := (hstep 1).1
    have h2 := hne 2 1
    rw [hp1] at h
    simp [N] at h
    rw [hq1] at h2
    omega
  have hq2 : q 2 = 4 := by
    have h : q 2 ∈ N.getD (q 1) [] := (hstep 1).2
    have h2 := hne 2 2
    rw [hq1] at h
    simp [N] at h
    rw [hp2] at h2
    omega
  have hp3 : p 3 = 6 := by
    have h : p 3 ∈ N.getD (p 2) [] := (hstep 2).1
    have h2 := hne 3 2
    rw [hp2] at h
    simp [N] at h
    rw [hq2] at h2
    omega
  have hq3 : q 3 = 7 := by
    have h : q 3 ∈ N.getD (q 2) [] := (hstep 2).2
    have h2 := hne 3 3
    rw [hq2] at h
    simp [N] at h
    rw [hp3] at h2
    omega
  have hp4 : p 4 = 8 := by
    have h : p 4 ∈ N.getD (p 3) [] := (hstep 3).1
    have h2 := hne 4 3
    rw [hp3] at h
    simp [N] at h
    rw [hq3] at h2
    omega
  have hq4 : q 4 = 9 := by
    have h : q 4 ∈ N.getD (q 3) [] := (hstep 3).2
    have h2 := hne 4 4
    rw [hq3] at h
    simp [N] at h
    rw [hp4] at h2
    omega
  have hp5 : p 5 = 10 := by
    have h : p 5 ∈ N.getD (p 4) [] := (hstep 4).1
    have h2 := hne 5 4
    rw [hp4] at h
    simp [N] at h
    rw [hq4] at h2
    omega
  have hq5 : q 5 = 11 := by
    have h : q 5 ∈ N.getD (q 4) [] := (hstep 4).2
    have h2 := hne 5 5
    rw [hq4] at h
    simp [N] at h
    rw [hp5] at h2
    omega
  have hp6 : p 6 = 12 := by
    have h : p 6 ∈ N.getD (p 5) [] := (hstep 5).1
    have h2 := hne 6 5
    rw [hp5] at h
    simp [N] at h
    rw [hq5] at h2
    omega
  have hq6 : q 6 = 13 := by
    have h : q 6 ∈ N.getD (q 5) [] := (hstep 5).2
    have h2 := hne 6 6
    rw [hq5] at h
    simp [N] at h
    rw [hp6] at h2
    omega
  have hp7 : p 7 = 14 := by
    have h : p 7 ∈ N.getD (p 6) [] := (hstep 6).1
    have h2 := hne 7 6
    rw [hp6] at h
    simp [N] at h
    rw [hq6] at h2
    omega
  have hq7 : q 7 = 15 := by
    have h : q 7 ∈ N.getD (q 6) [] := (hstep 6).2
    have h2 := hne 7 7
    rw [hq6] at h
    simp [N] at h
    rw [hp7] at h2
    omega
  have hp8 : p 8 = 16 := by
    have h : p 8 ∈ N.getD (p 7) [] := (hstep 7).1
    have h2 := hne 8 7
    rw [hp7] at h
    simp [N] at h
    rw [hq7] at h2
    omega
  have hq8 : q 8 = 17 := by
    have h : q 8 ∈ N.getD (q 7) [] := (hstep 7).2
    have h2 := hne 8 8
    rw [hq7] at h
    simp [N] at h
    rw [hp8] at h2
    omega
  have hp9 : p 9 = 18 := by
    have h : p 9 ∈ N.getD (p 8) [] := (hstep 8).1
    have h2 := hne 9 8
    rw [hp8] at h
    simp [N] at h
    rw [hq8] at h2
    omega
  have hq9 : q 9 = 19 := by
    have h : q 9 ∈ N.getD (q 8) [] := (hstep 8).2
    have h2 := hne 9 9
    rw [hq8] at h
    simp [N] at h
    rw [hp9] at h2
    omega
  have hp10 : p 10 = 20 := by
    have h : p 10 ∈ N.getD (p 9) [] := (hstep 9).1
    have h2 := hne 10 9
    rw [hp9] at h
    simp [N] at h
    rw [hq9] at h2
    omega
  have hq10 : q 10 = 0 := by
    have h : q 10 ∈ N.getD (q 9) [] := (hstep 9).2
    have h2 := hne 10 10
    rw [hq9] at h
    simp [N] at h
    rw [hp10] at h2
    omega
  exact hne 0 10 (by omega)

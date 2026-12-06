import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28364 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [0, 16], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp, hq, hs, hd⟩
  have a0 : p 0 = 0 := hp
  have b0 : q 0 = 1 := hq
  have a1 : p 1 = 2 := by
    have h := (hs 0).1
    rw [a0] at h
    simp [N] at h
    have := hd 1 0
    omega
  have b1 : q 1 = 3 := by
    have h := (hs 0).2
    rw [b0] at h
    simp [N] at h
    have := hd 1 1
    omega
  have a2 : p 2 = 4 := by
    have h := (hs 1).1
    rw [a1] at h
    simp [N] at h
    have := hd 2 1
    omega
  have b2 : q 2 = 5 := by
    have h := (hs 1).2
    rw [b1] at h
    simp [N] at h
    have := hd 2 2
    omega
  have a3 : p 3 = 6 := by
    have h := (hs 2).1
    rw [a2] at h
    simp [N] at h
    have := hd 3 2
    omega
  have b3 : q 3 = 7 := by
    have h := (hs 2).2
    rw [b2] at h
    simp [N] at h
    have := hd 3 3
    omega
  have a4 : p 4 = 8 := by
    have h := (hs 3).1
    rw [a3] at h
    simp [N] at h
    have := hd 4 3
    omega
  have b4 : q 4 = 9 := by
    have h := (hs 3).2
    rw [b3] at h
    simp [N] at h
    have := hd 4 4
    omega
  have a5 : p 5 = 10 := by
    have h := (hs 4).1
    rw [a4] at h
    simp [N] at h
    have := hd 5 4
    omega
  have b5 : q 5 = 11 := by
    have h := (hs 4).2
    rw [b4] at h
    simp [N] at h
    have := hd 5 5
    omega
  have a6 : p 6 = 12 := by
    have h := (hs 5).1
    rw [a5] at h
    simp [N] at h
    have := hd 6 5
    omega
  have b6 : q 6 = 13 := by
    have h := (hs 5).2
    rw [b5] at h
    simp [N] at h
    have := hd 6 6
    omega
  have a7 : p 7 = 14 := by
    have h := (hs 6).1
    rw [a6] at h
    simp [N] at h
    have := hd 7 6
    omega
  have b7 : q 7 = 15 := by
    have h := (hs 6).2
    rw [b6] at h
    simp [N] at h
    have := hd 7 7
    omega
  have a8 : p 8 = 16 := by
    have h := (hs 7).1
    rw [a7] at h
    simp [N] at h
    have := hd 8 7
    omega
  have h := (hs 7).2
  rw [b7] at h
  simp [N] at h
  have := hd 0 8
  have := hd 8 8
  omega

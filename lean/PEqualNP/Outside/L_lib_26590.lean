import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26590 : let N : List (List ℕ) := [[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]]
¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  have key : ∀ a1 ∈ ([1, 3, 5, 0, 2, 4] : List ℕ), ∀ b1 ∈ [1, 3, 5, 0, 2, 4],
      ∀ a2 ∈ [1, 3, 5, 0, 2, 4], ∀ b2 ∈ [1, 3, 5, 0, 2, 4],
      ∀ a3 ∈ [1, 3, 5, 0, 2, 4], ∀ b3 ∈ [1, 3, 5, 0, 2, 4],
      a1 ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD 2 [] →
      b1 ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD 4 [] →
      a2 ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD a1 [] →
      b2 ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD b1 [] →
      a3 ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD a2 [] →
      b3 ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD b2 [] →
      ¬ ((2 ≠ b1 ∧ 2 ≠ b2 ∧ 2 ≠ b3) ∧ (a1 ≠ 4 ∧ a1 ≠ b1 ∧ a1 ≠ b2 ∧ a1 ≠ b3) ∧
         (a2 ≠ 4 ∧ a2 ≠ b1 ∧ a2 ≠ b2 ∧ a2 ≠ b3) ∧ (a3 ≠ 4 ∧ a3 ≠ b1 ∧ a3 ≠ b2 ∧ a3 ≠ b3)) := by
    set_option synthInstance.maxHeartbeats 400000 in
    set_option synthInstance.maxSize 4096 in
    decide +kernel
  have inr : ∀ x y : ℕ, y ∈ ([[1, 3, 5], [3, 4], [0, 1], [0, 2, 5], [0, 3, 5], [2, 3]] : List (List ℕ)).getD x [] →
      y ∈ [1, 3, 5, 0, 2, 4] := by
    intro x y h
    rcases x with _ | _ | _ | _ | _ | _ | x <;> simp at h ⊢ <;> omega
  intro N
  rintro ⟨p, q, hp, hq, hs, hd⟩
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  rw [hp, hq] at s0
  exact key (p 1) (inr _ _ s0.1) (q 1) (inr _ _ s0.2) (p 2) (inr _ _ s1.1) (q 2) (inr _ _ s1.2)
    (p 3) (inr _ _ s2.1) (q 3) (inr _ _ s2.2) s0.1 s0.2 s1.1 s1.2 s2.1 s2.2
    ⟨⟨by simpa [hp] using hd 0 1, by simpa [hp] using hd 0 2, by simpa [hp] using hd 0 3⟩,
     ⟨by simpa [hq] using hd 1 0, hd 1 1, hd 1 2, hd 1 3⟩,
     ⟨by simpa [hq] using hd 2 0, hd 2 1, hd 2 2, hd 2 3⟩,
     ⟨by simpa [hq] using hd 3 0, hd 3 1, hd 3 2, hd 3 3⟩⟩

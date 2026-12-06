import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26911

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
theorem key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (a4 = true) →
    (b5 = true) →
    (a0 = true → a1 = true ∨ a2 = true ∨ a7 = true) →
    (a1 = true → a0 = true ∨ a2 = true ∨ a3 = true ∨ a5 = true ∨ a6 = true) →
    (a2 = true → a1 = true ∨ a3 = true ∨ a4 = true) →
    (a3 = true → a0 = true ∨ a1 = true ∨ a4 = true) →
    (a4 = true → a0 = true ∨ a1 = true) →
    (a5 = true → a0 = true ∨ a7 = true) →
    (a6 = true → a0 = true ∨ a2 = true ∨ a3 = true ∨ a5 = true) →
    (a7 = true → a2 = true ∨ a4 = true) →
    (b0 = true → b1 = true ∨ b2 = true ∨ b7 = true) →
    (b1 = true → b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true ∨ b6 = true) →
    (b2 = true → b1 = true ∨ b3 = true ∨ b4 = true) →
    (b3 = true → b0 = true ∨ b1 = true ∨ b4 = true) →
    (b4 = true → b0 = true ∨ b1 = true) →
    (b5 = true → b0 = true ∨ b7 = true) →
    (b6 = true → b0 = true ∨ b2 = true ∨ b3 = true ∨ b5 = true) →
    (b7 = true → b2 = true ∨ b4 = true) →
    (¬ (a0 = true ∧ b0 = true)) →
    (¬ (a1 = true ∧ b1 = true)) →
    (¬ (a2 = true ∧ b2 = true)) →
    (¬ (a3 = true ∧ b3 = true)) →
    (¬ (a4 = true ∧ b4 = true)) →
    (¬ (a5 = true ∧ b5 = true)) →
    (¬ (a6 = true ∧ b6 = true)) →
    (¬ (a7 = true ∧ b7 = true)) → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26911

open PEqualNP.Outside.L_lib_26911 in
theorem PEqualNP.Outside.L_lib_26911 : let N : List (List ℕ) := [[1, 2, 7], [0, 2, 3, 5, 6], [1, 3, 4], [0, 1, 4], [0, 1], [0, 7], [0, 2, 3, 5], [2, 4]]
¬ (∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  classical
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have ca0 : (∃ i, p i = 0) → (∃ i, p i = 1) ∨ (∃ i, p i = 2) ∨ (∃ i, p i = 7) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (⟨_, h⟩))]
  have ca1 : (∃ i, p i = 1) → (∃ i, p i = 0) ∨ (∃ i, p i = 2) ∨ (∃ i, p i = 3) ∨ (∃ i, p i = 5) ∨ (∃ i, p i = 6) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (Or.inl ⟨_, h⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩))), Or.inr (Or.inr (Or.inr (Or.inr (⟨_, h⟩))))]
  have ca2 : (∃ i, p i = 2) → (∃ i, p i = 1) ∨ (∃ i, p i = 3) ∨ (∃ i, p i = 4) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (⟨_, h⟩))]
  have ca3 : (∃ i, p i = 3) → (∃ i, p i = 0) ∨ (∃ i, p i = 1) ∨ (∃ i, p i = 4) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (⟨_, h⟩))]
  have ca4 : (∃ i, p i = 4) → (∃ i, p i = 0) ∨ (∃ i, p i = 1) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (⟨_, h⟩)]
  have ca5 : (∃ i, p i = 5) → (∃ i, p i = 0) ∨ (∃ i, p i = 7) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (⟨_, h⟩)]
  have ca6 : (∃ i, p i = 6) → (∃ i, p i = 0) ∨ (∃ i, p i = 2) ∨ (∃ i, p i = 3) ∨ (∃ i, p i = 5) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (Or.inl ⟨_, h⟩)), Or.inr (Or.inr (Or.inr (⟨_, h⟩)))]
  have ca7 : (∃ i, p i = 7) → (∃ i, p i = 2) ∨ (∃ i, p i = 4) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).1
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (⟨_, h⟩)]
  have cb0 : (∃ i, q i = 0) → (∃ i, q i = 1) ∨ (∃ i, q i = 2) ∨ (∃ i, q i = 7) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (⟨_, h⟩))]
  have cb1 : (∃ i, q i = 1) → (∃ i, q i = 0) ∨ (∃ i, q i = 2) ∨ (∃ i, q i = 3) ∨ (∃ i, q i = 5) ∨ (∃ i, q i = 6) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (Or.inl ⟨_, h⟩)), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h⟩))), Or.inr (Or.inr (Or.inr (Or.inr (⟨_, h⟩))))]
  have cb2 : (∃ i, q i = 2) → (∃ i, q i = 1) ∨ (∃ i, q i = 3) ∨ (∃ i, q i = 4) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (⟨_, h⟩))]
  have cb3 : (∃ i, q i = 3) → (∃ i, q i = 0) ∨ (∃ i, q i = 1) ∨ (∃ i, q i = 4) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (⟨_, h⟩))]
  have cb4 : (∃ i, q i = 4) → (∃ i, q i = 0) ∨ (∃ i, q i = 1) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (⟨_, h⟩)]
  have cb5 : (∃ i, q i = 5) → (∃ i, q i = 0) ∨ (∃ i, q i = 7) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (⟨_, h⟩)]
  have cb6 : (∃ i, q i = 6) → (∃ i, q i = 0) ∨ (∃ i, q i = 2) ∨ (∃ i, q i = 3) ∨ (∃ i, q i = 5) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h|h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (Or.inl ⟨_, h⟩), Or.inr (Or.inr (Or.inl ⟨_, h⟩)), Or.inr (Or.inr (Or.inr (⟨_, h⟩)))]
  have cb7 : (∃ i, q i = 7) → (∃ i, q i = 2) ∨ (∃ i, q i = 4) := by
    rintro ⟨i, hi⟩
    have hh := (hstep i).2
    rw [hi] at hh
    simp [N] at hh
    rcases hh with h|h
    exacts [Or.inl ⟨_, h⟩, Or.inr (⟨_, h⟩)]
  have d0 : ¬ ((∃ i, p i = 0) ∧ (∃ i, q i = 0)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d1 : ¬ ((∃ i, p i = 1) ∧ (∃ i, q i = 1)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d2 : ¬ ((∃ i, p i = 2) ∧ (∃ i, q i = 2)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d3 : ¬ ((∃ i, p i = 3) ∧ (∃ i, q i = 3)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d4 : ¬ ((∃ i, p i = 4) ∧ (∃ i, q i = 4)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d5 : ¬ ((∃ i, p i = 5) ∧ (∃ i, q i = 5)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d6 : ¬ ((∃ i, p i = 6) ∧ (∃ i, q i = 6)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  have d7 : ¬ ((∃ i, p i = 7) ∧ (∃ i, q i = 7)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact hdisj i j (hi.trans hj.symm)
  exact key (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ i, q i = 0)) (decide (∃ i, q i = 1)) (decide (∃ i, q i = 2)) (decide (∃ i, q i = 3)) (decide (∃ i, q i = 4)) (decide (∃ i, q i = 5)) (decide (∃ i, q i = 6)) (decide (∃ i, q i = 7))
    (by simpa using ⟨0, hp0⟩)
    (by simpa using ⟨0, hq0⟩)
    (by simpa using ca0)
    (by simpa using ca1)
    (by simpa using ca2)
    (by simpa using ca3)
    (by simpa using ca4)
    (by simpa using ca5)
    (by simpa using ca6)
    (by simpa using ca7)
    (by simpa using cb0)
    (by simpa using cb1)
    (by simpa using cb2)
    (by simpa using cb3)
    (by simpa using cb4)
    (by simpa using cb5)
    (by simpa using cb6)
    (by simpa using cb7)
    (by simpa using d0)
    (by simpa using d1)
    (by simpa using d2)
    (by simpa using d3)
    (by simpa using d4)
    (by simpa using d5)
    (by simpa using d6)
    (by simpa using d7)

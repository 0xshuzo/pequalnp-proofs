import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_28082 : (
  let N : List (List ℕ) := [[2, 7, 12], [2, 3, 4, 5, 6], [3, 7, 8], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [1, 13], [1, 14], [1, 15], [1, 16], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have key : ∀ xa0 xb0 : Bool, xa0 = true → ¬ (xa0 = true ∧ xb0 = true) → ∀ xa1 xb1 : Bool, xb1 = true → ¬ (xa1 = true ∧ xb1 = true) → ∀ xa2 xb2 : Bool, ¬ (xa2 = true ∧ xb2 = true) → ∀ xa3 xb3 : Bool, ¬ (xa3 = true ∧ xb3 = true) → ∀ xa4 xb4 : Bool, ¬ (xa4 = true ∧ xb4 = true) → ∀ xa5 xb5 : Bool, ¬ (xa5 = true ∧ xb5 = true) → ∀ xa6 xb6 : Bool, ¬ (xa6 = true ∧ xb6 = true) → (xa1 = true → (xa2 = true ∨ xa3 = true ∨ xa4 = true ∨ xa5 = true ∨ xa6 = true)) → (xb1 = true → (xb2 = true ∨ xb3 = true ∨ xb4 = true ∨ xb5 = true ∨ xb6 = true)) → ∀ xa7 xb7 : Bool, ¬ (xa7 = true ∧ xb7 = true) → ∀ xa8 xb8 : Bool, ¬ (xa8 = true ∧ xb8 = true) → (xa2 = true → (xa3 = true ∨ xa7 = true ∨ xa8 = true)) → (xb2 = true → (xb3 = true ∨ xb7 = true ∨ xb8 = true)) → ∀ xa9 xb9 : Bool, ¬ (xa9 = true ∧ xb9 = true) → (xa3 = true → (xa4 = true ∨ xa8 = true ∨ xa9 = true)) → (xb3 = true → (xb4 = true ∨ xb8 = true ∨ xb9 = true)) → ∀ xa10 xb10 : Bool, ¬ (xa10 = true ∧ xb10 = true) → (xa4 = true → (xa5 = true ∨ xa9 = true ∨ xa10 = true)) → (xb4 = true → (xb5 = true ∨ xb9 = true ∨ xb10 = true)) → ∀ xa11 xb11 : Bool, ¬ (xa11 = true ∧ xb11 = true) → (xa5 = true → (xa6 = true ∨ xa10 = true ∨ xa11 = true)) → (xb5 = true → (xb6 = true ∨ xb10 = true ∨ xb11 = true)) → (xa6 = true → (xa0 = true ∨ xa11 = true)) → (xb6 = true → (xb0 = true ∨ xb11 = true)) → ∀ xa12 xb12 : Bool, ¬ (xa12 = true ∧ xb12 = true) → (xa0 = true → (xa2 = true ∨ xa7 = true ∨ xa12 = true)) → (xb0 = true → (xb2 = true ∨ xb7 = true ∨ xb12 = true)) → ∀ xa13 xb13 : Bool, ¬ (xa13 = true ∧ xb13 = true) → (xa7 = true → (xa8 = true ∨ xa12 = true ∨ xa13 = true)) → (xb7 = true → (xb8 = true ∨ xb12 = true ∨ xb13 = true)) → (xa12 = true → (xa1 = true ∨ xa13 = true)) → (xb12 = true → (xb1 = true ∨ xb13 = true)) → ∀ xa14 xb14 : Bool, ¬ (xa14 = true ∧ xb14 = true) → (xa8 = true → (xa9 = true ∨ xa13 = true ∨ xa14 = true)) → (xb8 = true → (xb9 = true ∨ xb13 = true ∨ xb14 = true)) → (xa13 = true → (xa1 = true ∨ xa14 = true)) → (xb13 = true → (xb1 = true ∨ xb14 = true)) → ∀ xa15 xb15 : Bool, ¬ (xa15 = true ∧ xb15 = true) → (xa9 = true → (xa10 = true ∨ xa14 = true ∨ xa15 = true)) → (xb9 = true → (xb10 = true ∨ xb14 = true ∨ xb15 = true)) → (xa14 = true → (xa1 = true ∨ xa15 = true)) → (xb14 = true → (xb1 = true ∨ xb15 = true)) → ∀ xa16 xb16 : Bool, ¬ (xa16 = true ∧ xb16 = true) → (xa10 = true → (xa11 = true ∨ xa15 = true ∨ xa16 = true)) → (xb10 = true → (xb11 = true ∨ xb15 = true ∨ xb16 = true)) → (xa11 = true → (xa0 = true ∨ xa16 = true)) → (xb11 = true → (xb0 = true ∨ xb16 = true)) → (xa15 = true → (xa1 = true ∨ xa16 = true)) → (xb15 = true → (xb1 = true ∨ xb16 = true)) → (xa16 = true → (xa0 = true ∨ xa1 = true)) → (xb16 = true → (xb0 = true ∨ xb1 = true)) → False := by decide +kernel
  exact key (decide (∃ i, p i = 0)) (decide (∃ j, q j = 0)) (by simpa using (⟨0, hp0⟩ : (∃ i, p i = 0))) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 1)) (decide (∃ j, q j = 1)) (by simpa using (⟨0, hq0⟩ : (∃ j, q j = 1))) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 2)) (decide (∃ j, q j = 2)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 3)) (decide (∃ j, q j = 3)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 4)) (decide (∃ j, q j = 4)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 5)) (decide (∃ j, q j = 5)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 6)) (decide (∃ j, q j = 6)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩))))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩))))) (decide (∃ i, p i = 7)) (decide (∃ j, q j = 7)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 8)) (decide (∃ j, q j = 8)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 9)) (decide (∃ j, q j = 9)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 10)) (decide (∃ j, q j = 10)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 11)) (decide (∃ j, q j = 11)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 12)) (decide (∃ j, q j = 12)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 13)) (decide (∃ j, q j = 13)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 14)) (decide (∃ j, q j = 14)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 15)) (decide (∃ j, q j = 15)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 16)) (decide (∃ j, q j = 16)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (⟨i + 1, h⟩))

import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26845 : (
  let N : List (List ℕ) := [[1, 3], [3, 5], [1, 3, 4, 6, 7], [1, 5], [0, 1, 3, 6], [0, 1, 2, 3, 4, 6, 7], [0, 1, 3], [0, 1, 3, 4, 6]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have key : ∀ xa0 xb0 : Bool, xa0 = true → ¬ (xa0 = true ∧ xb0 = true) → ∀ xa2 xb2 : Bool, xb2 = true → ¬ (xa2 = true ∧ xb2 = true) → ∀ xa1 xb1 : Bool, ¬ (xa1 = true ∧ xb1 = true) → ∀ xa3 xb3 : Bool, ¬ (xa3 = true ∧ xb3 = true) → (xa0 = true → (xa1 = true ∨ xa3 = true)) → (xb0 = true → (xb1 = true ∨ xb3 = true)) → ∀ xa4 xb4 : Bool, ¬ (xa4 = true ∧ xb4 = true) → ∀ xa5 xb5 : Bool, ¬ (xa5 = true ∧ xb5 = true) → (xa1 = true → (xa3 = true ∨ xa5 = true)) → (xb1 = true → (xb3 = true ∨ xb5 = true)) → (xa3 = true → (xa1 = true ∨ xa5 = true)) → (xb3 = true → (xb1 = true ∨ xb5 = true)) → ∀ xa6 xb6 : Bool, ¬ (xa6 = true ∧ xb6 = true) → (xa4 = true → (xa0 = true ∨ xa1 = true ∨ xa3 = true ∨ xa6 = true)) → (xb4 = true → (xb0 = true ∨ xb1 = true ∨ xb3 = true ∨ xb6 = true)) → (xa6 = true → (xa0 = true ∨ xa1 = true ∨ xa3 = true)) → (xb6 = true → (xb0 = true ∨ xb1 = true ∨ xb3 = true)) → ∀ xa7 xb7 : Bool, ¬ (xa7 = true ∧ xb7 = true) → (xa2 = true → (xa1 = true ∨ xa3 = true ∨ xa4 = true ∨ xa6 = true ∨ xa7 = true)) → (xb2 = true → (xb1 = true ∨ xb3 = true ∨ xb4 = true ∨ xb6 = true ∨ xb7 = true)) → (xa5 = true → (xa0 = true ∨ xa1 = true ∨ xa2 = true ∨ xa3 = true ∨ xa4 = true ∨ xa6 = true ∨ xa7 = true)) → (xb5 = true → (xb0 = true ∨ xb1 = true ∨ xb2 = true ∨ xb3 = true ∨ xb4 = true ∨ xb6 = true ∨ xb7 = true)) → (xa7 = true → (xa0 = true ∨ xa1 = true ∨ xa3 = true ∨ xa4 = true ∨ xa6 = true)) → (xb7 = true → (xb0 = true ∨ xb1 = true ∨ xb3 = true ∨ xb4 = true ∨ xb6 = true)) → False := by decide +kernel
  exact key (decide (∃ i, p i = 0)) (decide (∃ j, q j = 0)) (by simpa using (⟨0, hp0⟩ : (∃ i, p i = 0))) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 2)) (decide (∃ j, q j = 2)) (by simpa using (⟨0, hq0⟩ : (∃ j, q j = 2))) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 1)) (decide (∃ j, q j = 1)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 3)) (decide (∃ j, q j = 3)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 4)) (decide (∃ j, q j = 4)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 5)) (decide (∃ j, q j = 5)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 6)) (decide (∃ j, q j = 6)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))) (by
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
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 7)) (decide (∃ j, q j = 7)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩))))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).1
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩))))))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩))))))) (by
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
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))))

import Mathlib
import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 400000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_28188 : (
  let N : List (List ℕ) := [[1, 9, 16], [2, 9], [3, 10], [4, 11], [6, 12], [1, 2, 3, 4, 6, 7, 8], [7, 12, 13], [8, 14], [0, 15], [10, 16], [11, 17], [4, 12, 18], [13, 19], [14, 19, 20, 21], [15, 21], [0, 22], [5, 17], [5, 18], [5, 19], [5, 20], [5, 21], [5, 22], [0, 5, 7, 10, 13, 17]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have key : ∀ xa0 xb0 : Bool, xa0 = true → ¬ (xa0 = true ∧ xb0 = true) → ∀ xa5 xb5 : Bool, xb5 = true → ¬ (xa5 = true ∧ xb5 = true) → ∀ xa1 xb1 : Bool, ¬ (xa1 = true ∧ xb1 = true) → ∀ xa2 xb2 : Bool, ¬ (xa2 = true ∧ xb2 = true) → ∀ xa9 xb9 : Bool, ¬ (xa9 = true ∧ xb9 = true) → (xa1 = true → (xa2 = true ∨ xa9 = true)) → (xb1 = true → (xb2 = true ∨ xb9 = true)) → ∀ xa16 xb16 : Bool, ¬ (xa16 = true ∧ xb16 = true) → (xa0 = true → (xa1 = true ∨ xa9 = true ∨ xa16 = true)) → (xb0 = true → (xb1 = true ∨ xb9 = true ∨ xb16 = true)) → ∀ xa10 xb10 : Bool, ¬ (xa10 = true ∧ xb10 = true) → (xa9 = true → (xa10 = true ∨ xa16 = true)) → (xb9 = true → (xb10 = true ∨ xb16 = true)) → ∀ xa17 xb17 : Bool, ¬ (xa17 = true ∧ xb17 = true) → (xa16 = true → (xa5 = true ∨ xa17 = true)) → (xb16 = true → (xb5 = true ∨ xb17 = true)) → ∀ xa3 xb3 : Bool, ¬ (xa3 = true ∧ xb3 = true) → (xa2 = true → (xa3 = true ∨ xa10 = true)) → (xb2 = true → (xb3 = true ∨ xb10 = true)) → ∀ xa18 xb18 : Bool, ¬ (xa18 = true ∧ xb18 = true) → (xa17 = true → (xa5 = true ∨ xa18 = true)) → (xb17 = true → (xb5 = true ∨ xb18 = true)) → ∀ xa11 xb11 : Bool, ¬ (xa11 = true ∧ xb11 = true) → (xa10 = true → (xa11 = true ∨ xa17 = true)) → (xb10 = true → (xb11 = true ∨ xb17 = true)) → ∀ xa4 xb4 : Bool, ¬ (xa4 = true ∧ xb4 = true) → (xa3 = true → (xa4 = true ∨ xa11 = true)) → (xb3 = true → (xb4 = true ∨ xb11 = true)) → ∀ xa12 xb12 : Bool, ¬ (xa12 = true ∧ xb12 = true) → (xa11 = true → (xa4 = true ∨ xa12 = true ∨ xa18 = true)) → (xb11 = true → (xb4 = true ∨ xb12 = true ∨ xb18 = true)) → ∀ xa19 xb19 : Bool, ¬ (xa19 = true ∧ xb19 = true) → (xa18 = true → (xa5 = true ∨ xa19 = true)) → (xb18 = true → (xb5 = true ∨ xb19 = true)) → ∀ xa6 xb6 : Bool, ¬ (xa6 = true ∧ xb6 = true) → (xa4 = true → (xa6 = true ∨ xa12 = true)) → (xb4 = true → (xb6 = true ∨ xb12 = true)) → ∀ xa13 xb13 : Bool, ¬ (xa13 = true ∧ xb13 = true) → (xa12 = true → (xa13 = true ∨ xa19 = true)) → (xb12 = true → (xb13 = true ∨ xb19 = true)) → ∀ xa20 xb20 : Bool, ¬ (xa20 = true ∧ xb20 = true) → (xa19 = true → (xa5 = true ∨ xa20 = true)) → (xb19 = true → (xb5 = true ∨ xb20 = true)) → ∀ xa21 xb21 : Bool, ¬ (xa21 = true ∧ xb21 = true) → (xa20 = true → (xa5 = true ∨ xa21 = true)) → (xb20 = true → (xb5 = true ∨ xb21 = true)) → ∀ xa22 xb22 : Bool, ¬ (xa22 = true ∧ xb22 = true) → (xa21 = true → (xa5 = true ∨ xa22 = true)) → (xb21 = true → (xb5 = true ∨ xb22 = true)) → ∀ xa7 xb7 : Bool, ¬ (xa7 = true ∧ xb7 = true) → (xa6 = true → (xa7 = true ∨ xa12 = true ∨ xa13 = true)) → (xb6 = true → (xb7 = true ∨ xb12 = true ∨ xb13 = true)) → (xa22 = true → (xa0 = true ∨ xa5 = true ∨ xa7 = true ∨ xa10 = true ∨ xa13 = true ∨ xa17 = true)) → (xb22 = true → (xb0 = true ∨ xb5 = true ∨ xb7 = true ∨ xb10 = true ∨ xb13 = true ∨ xb17 = true)) → ∀ xa8 xb8 : Bool, ¬ (xa8 = true ∧ xb8 = true) → (xa5 = true → (xa1 = true ∨ xa2 = true ∨ xa3 = true ∨ xa4 = true ∨ xa6 = true ∨ xa7 = true ∨ xa8 = true)) → (xb5 = true → (xb1 = true ∨ xb2 = true ∨ xb3 = true ∨ xb4 = true ∨ xb6 = true ∨ xb7 = true ∨ xb8 = true)) → ∀ xa14 xb14 : Bool, ¬ (xa14 = true ∧ xb14 = true) → (xa7 = true → (xa8 = true ∨ xa14 = true)) → (xb7 = true → (xb8 = true ∨ xb14 = true)) → (xa13 = true → (xa14 = true ∨ xa19 = true ∨ xa20 = true ∨ xa21 = true)) → (xb13 = true → (xb14 = true ∨ xb19 = true ∨ xb20 = true ∨ xb21 = true)) → ∀ xa15 xb15 : Bool, ¬ (xa15 = true ∧ xb15 = true) → (xa8 = true → (xa0 = true ∨ xa15 = true)) → (xb8 = true → (xb0 = true ∨ xb15 = true)) → (xa14 = true → (xa15 = true ∨ xa21 = true)) → (xb14 = true → (xb15 = true ∨ xb21 = true)) → (xa15 = true → (xa0 = true ∨ xa22 = true)) → (xb15 = true → (xb0 = true ∨ xb22 = true)) → False := by decide +kernel
  exact key (decide (∃ i, p i = 0)) (decide (∃ j, q j = 0)) (by simpa using (⟨0, hp0⟩ : (∃ i, p i = 0))) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 5)) (decide (∃ j, q j = 5)) (by simpa using (⟨0, hq0⟩ : (∃ j, q j = 5))) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 1)) (decide (∃ j, q j = 1)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 2)) (decide (∃ j, q j = 2)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (decide (∃ i, p i = 9)) (decide (∃ j, q j = 9)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 10)) (decide (∃ j, q j = 10)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 17)) (decide (∃ j, q j = 17)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 3)) (decide (∃ j, q j = 3)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 18)) (decide (∃ j, q j = 18)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 11)) (decide (∃ j, q j = 11)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 4)) (decide (∃ j, q j = 4)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (Or.inr (⟨i + 1, h⟩))) (decide (∃ i, p i = 19)) (decide (∃ j, q j = 19)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 13)) (decide (∃ j, q j = 13)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 20)) (decide (∃ j, q j = 20)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 21)) (decide (∃ j, q j = 21)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 22)) (decide (∃ j, q j = 22)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (⟨i + 1, h⟩)) (decide (∃ i, p i = 7)) (decide (∃ j, q j = 7)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      rcases hs with h | h | h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))))) (by
      intro h
      simp only [decide_eq_true_eq] at h ⊢
      obtain ⟨i, hi⟩ := h
      have hs := (hstep i).2
      rw [hi] at hs
      simp at hs
      rcases hs with h | h | h | h | h | h
      · exact Or.inl (⟨i + 1, h⟩)
      · exact Or.inr (Or.inl (⟨i + 1, h⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨i + 1, h⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))))) (decide (∃ i, p i = 8)) (decide (∃ j, q j = 8)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩))))))) (decide (∃ i, p i = 14)) (decide (∃ j, q j = 14)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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
      · exact Or.inr (Or.inr (Or.inr (⟨i + 1, h⟩)))) (decide (∃ i, p i = 15)) (decide (∃ j, q j = 15)) (by rintro ⟨h1, h2⟩; simp only [decide_eq_true_eq] at h1 h2; obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2; exact hdisj i j (hi.trans hj.symm)) (by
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

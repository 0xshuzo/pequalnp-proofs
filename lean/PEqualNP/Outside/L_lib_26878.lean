import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26878 : (
  let N : List (List ℕ) := [[1, 4], [3, 4], [0, 1, 3], [0, 4], [1, 2, 3, 6, 7], [0, 1, 4], [1, 4, 5, 7], [0, 1, 3]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  classical
  have hN : ∀ u w, w ∈ ([[1, 4], [3, 4], [0, 1, 3], [0, 4], [1, 2, 3, 6, 7], [0, 1, 4], [1, 4, 5, 7], [0, 1, 3]] : List (List ℕ)).getD u [] → w < 8 := by
    intro u w h
    by_cases hu : u < 8
    · interval_cases u <;> simp at h <;> omega
    · rw [List.getD_eq_default _ _ (by simp; omega)] at h
      simp at h
  have key : ∀ a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ¬ (([a0, a1, a2, a3, a4, a5, a6, a7] : List Bool).getD 2 false = true ∧ ([b0, b1, b2, b3, b4, b5, b6, b7] : List Bool).getD 7 false = true ∧
      (∀ v, v < 8 → ([a0, a1, a2, a3, a4, a5, a6, a7] : List Bool).getD v false = true → ([b0, b1, b2, b3, b4, b5, b6, b7] : List Bool).getD v false = true → False) ∧
      (∀ v, v < 8 → ([a0, a1, a2, a3, a4, a5, a6, a7] : List Bool).getD v false = true → ∃ w ∈ ([[1, 4], [3, 4], [0, 1, 3], [0, 4], [1, 2, 3, 6, 7], [0, 1, 4], [1, 4, 5, 7], [0, 1, 3]] : List (List ℕ)).getD v [], ([a0, a1, a2, a3, a4, a5, a6, a7] : List Bool).getD w false = true) ∧
      (∀ v, v < 8 → ([b0, b1, b2, b3, b4, b5, b6, b7] : List Bool).getD v false = true → ∃ w ∈ ([[1, 4], [3, 4], [0, 1, 3], [0, 4], [1, 2, 3, 6, 7], [0, 1, 4], [1, 4, 5, 7], [0, 1, 3]] : List (List ℕ)).getD v [], ([b0, b1, b2, b3, b4, b5, b6, b7] : List Bool).getD w false = true)) := by
    decide +kernel
  apply key (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ j, q j = 0)) (decide (∃ j, q j = 1)) (decide (∃ j, q j = 2)) (decide (∃ j, q j = 3)) (decide (∃ j, q j = 4)) (decide (∃ j, q j = 5)) (decide (∃ j, q j = 6)) (decide (∃ j, q j = 7))
  have gA : ∀ v, v < 8 → ([decide (∃ i, p i = 0), decide (∃ i, p i = 1), decide (∃ i, p i = 2), decide (∃ i, p i = 3), decide (∃ i, p i = 4), decide (∃ i, p i = 5), decide (∃ i, p i = 6), decide (∃ i, p i = 7)] : List Bool).getD v false = decide (∃ i, p i = v) := by
    intro v hv
    interval_cases v <;> rfl
  have gB : ∀ v, v < 8 → ([decide (∃ j, q j = 0), decide (∃ j, q j = 1), decide (∃ j, q j = 2), decide (∃ j, q j = 3), decide (∃ j, q j = 4), decide (∃ j, q j = 5), decide (∃ j, q j = 6), decide (∃ j, q j = 7)] : List Bool).getD v false = decide (∃ j, q j = v) := by
    intro v hv
    interval_cases v <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gA 2 (by norm_num)]
    exact decide_eq_true ⟨0, hp0⟩
  · rw [gB 7 (by norm_num)]
    exact decide_eq_true ⟨0, hq0⟩
  · intro v hv ha hb
    rw [gA v hv, decide_eq_true_eq] at ha
    rw [gB v hv, decide_eq_true_eq] at hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact hdisj i j (hi.trans hj.symm)
  · intro v hv ha
    rw [gA v hv, decide_eq_true_eq] at ha
    obtain ⟨i, hi⟩ := ha
    have hs := (hstep i).1
    rw [hi] at hs
    refine ⟨p (i + 1), hs, ?_⟩
    rw [gA _ (hN _ _ hs), decide_eq_true_eq]
    exact ⟨i + 1, rfl⟩
  · intro v hv hb
    rw [gB v hv, decide_eq_true_eq] at hb
    obtain ⟨j, hj⟩ := hb
    have hs := (hstep j).2
    rw [hj] at hs
    refine ⟨q (j + 1), hs, ?_⟩
    rw [gB _ (hN _ _ hs), decide_eq_true_eq]
    exact ⟨j + 1, rfl⟩


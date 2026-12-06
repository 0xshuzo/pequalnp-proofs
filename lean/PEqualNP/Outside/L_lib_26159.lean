import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26159 :
    let N : List (List ℕ) := [[1, 2, 3], [0, 2, 3], [0, 3], [0, 1]]
  (¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) ∧
  (∀ x : ℕ, ((x ≠ 0 ∧ ∃ p : ℕ → ℕ, p 0 = 0 ∧ (∀ i : ℕ, p (i + 1) ∈ N.getD (p i) []) ∧ (∀ i : ℕ, (p i ≠ 2 ∧ p i ≠ x))) ∨
              (x ≠ 2 ∧ ∃ q : ℕ → ℕ, q 0 = 2 ∧ (∀ i : ℕ, q (i + 1) ∈ N.getD (q i) []) ∧ (∀ i : ℕ, (q i ≠ 0 ∧ q i ≠ x))))) := by
  intro N
  refine ⟨?_, ?_⟩
  · rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
    have hq1 : q 1 = 0 ∨ q 1 = 3 := by
      have := (hstep 0).2; rw [hq0] at this; simpa [N] using this
    have hq1' : q 1 = 3 := by
      rcases hq1 with h | h
      · exact absurd (hp0.trans h.symm) (hdisj 0 1)
      · exact h
    have hq2 : q 2 = 0 ∨ q 2 = 1 := by
      have := (hstep 1).2; rw [hq1'] at this; simpa [N] using this
    have hq2' : q 2 = 1 := by
      rcases hq2 with h | h
      · exact absurd (hp0.trans h.symm) (hdisj 0 2)
      · exact h
    have hp1 : p 1 = 1 ∨ p 1 = 2 ∨ p 1 = 3 := by
      have := (hstep 0).1; rw [hp0] at this; simpa [N] using this
    rcases hp1 with h | h | h
    · exact hdisj 1 2 (h.trans hq2'.symm)
    · exact hdisj 1 0 (h.trans hq0.symm)
    · exact hdisj 1 1 (h.trans hq1'.symm)
  · intro x
    by_cases hx0 : x = 0
    · subst hx0
      right
      refine ⟨by decide, fun i => if i = 0 then 2 else if i % 2 = 1 then 3 else 1, by simp, ?_, ?_⟩
      · intro i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp [N]
        · have h1 : i + 1 ≠ 0 := by omega
          have h2 : i ≠ 0 := by omega
          rcases Nat.mod_two_eq_zero_or_one i with h | h
          · have h3 : (i + 1) % 2 = 1 := by omega
            simp [N, h1, h2, h, h3]
          · have h3 : (i + 1) % 2 = 0 := by omega
            simp [N, h1, h2, h, h3]
      · intro i
        by_cases h0 : i = 0
        · simp [h0]
        · rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h0, h]
    · by_cases hx1 : x = 1
      · subst hx1
        left
        refine ⟨by decide, fun i => if i % 2 = 0 then 0 else 3, by simp, ?_, ?_⟩
        · intro i
          rcases Nat.mod_two_eq_zero_or_one i with h | h
          · have h3 : (i + 1) % 2 = 1 := by omega
            simp [N, h, h3]
          · have h3 : (i + 1) % 2 = 0 := by omega
            simp [N, h, h3]
        · intro i
          rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
      · left
        refine ⟨hx0, fun i => if i % 2 = 0 then 0 else 1, by simp, ?_, ?_⟩
        · intro i
          rcases Nat.mod_two_eq_zero_or_one i with h | h
          · have h3 : (i + 1) % 2 = 1 := by omega
            simp [N, h, h3]
          · have h3 : (i + 1) % 2 = 0 := by omega
            simp [N, h, h3]
        · intro i
          rcases Nat.mod_two_eq_zero_or_one i with h | h
          · simp only [h, if_true]; exact ⟨by decide, fun e => hx0 e.symm⟩
          · simp only [h]; exact ⟨by decide, fun e => hx1 e.symm⟩

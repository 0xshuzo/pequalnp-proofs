import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26425 : (let N : List (List ℕ) := [[2, 3, 4], [0, 4], [3, 6], [1, 4], [1, 5], [0, 6], [1, 7], [3, 4]]
∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  obtain ⟨f, hf1, hf0, hf3⟩ : ∃ f : ℕ → ℕ, f 1 = 0 ∧ f 0 = 3 ∧ f 3 = 1 :=
    ⟨fun x => if x = 1 then 0 else if x = 0 then 3 else 1, by simp, by simp, by simp⟩
  obtain ⟨g, hg2, hg6, hg7, hg4, hg5⟩ : ∃ g : ℕ → ℕ, g 2 = 6 ∧ g 6 = 7 ∧ g 7 = 4 ∧ g 4 = 5 ∧ g 5 = 6 :=
    ⟨fun x => if x = 2 then 6 else if x = 6 then 7 else if x = 7 then 4 else if x = 4 then 5 else 6,
      by simp, by simp, by simp, by simp, by simp⟩
  have hP : ∀ i : ℕ, f^[i] 1 = 1 ∨ f^[i] 1 = 0 ∨ f^[i] 1 = 3 := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h]
      · right; left; exact hf1
      · right; right; exact hf0
      · left; exact hf3
  have hQ : ∀ i : ℕ, g^[i] 2 = 2 ∨ g^[i] 2 = 6 ∨ g^[i] 2 = 7 ∨ g^[i] 2 = 4 ∨ g^[i] 2 = 5 := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h | h <;> rw [h]
      · right; left; exact hg2
      · right; right; left; exact hg6
      · right; right; right; left; exact hg7
      · right; right; right; right; exact hg4
      · right; left; exact hg5
  refine ⟨fun i => f^[i] 1, fun i => g^[i] 2, by simp, by simp, ?_, ?_⟩
  · intro i
    constructor
    · show f^[i + 1] 1 ∈ N.getD (f^[i] 1) []
      rw [Function.iterate_succ_apply']
      rcases hP i with h | h | h <;> rw [h]
      · rw [hf1]; decide
      · rw [hf0]; decide
      · rw [hf3]; decide
    · show g^[i + 1] 2 ∈ N.getD (g^[i] 2) []
      rw [Function.iterate_succ_apply']
      rcases hQ i with h | h | h | h | h <;> rw [h]
      · rw [hg2]; decide
      · rw [hg6]; decide
      · rw [hg7]; decide
      · rw [hg4]; decide
      · rw [hg5]; decide
  · intro i j
    show f^[i] 1 ≠ g^[j] 2
    rcases hP i with h | h | h <;> rcases hQ j with h' | h' | h' | h' | h' <;> rw [h, h'] <;> decide

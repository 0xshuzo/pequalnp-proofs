import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26746 : (
  let N : List (List ℕ) := [[1, 5], [2, 6], [3, 4], [4, 7], [0, 1], [1, 2], [2, 3], [0, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have np : ∀ v a b : ℕ, N.getD v [] = [a, b] → (∃ i, p i = v) → (∃ i, p i = a) ∨ (∃ i, p i = b) := by
    rintro v a b hN ⟨i, rfl⟩
    have h := (hstep i).1
    rw [hN] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr ⟨i + 1, h⟩
  have nq : ∀ v a b : ℕ, N.getD v [] = [a, b] → (∃ i, q i = v) → (∃ i, q i = a) ∨ (∃ i, q i = b) := by
    rintro v a b hN ⟨i, rfl⟩
    have h := (hstep i).2
    rw [hN] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact Or.inl ⟨i + 1, h⟩
    · exact Or.inr ⟨i + 1, h⟩
  have clash : ∀ v : ℕ, (∃ i, p i = v) → (∃ j, q j = v) → False := by
    rintro v ⟨i, hi⟩ ⟨j, hj⟩
    exact hdisj i j (hi.trans hj.symm)
  have pa2 : ∃ i, p i = 2 := ⟨0, hp0⟩
  have qa7 : ∃ j, q j = 7 := ⟨0, hq0⟩
  rcases np 2 3 4 rfl pa2 with pa3 | pa4
  · rcases np 3 4 7 rfl pa3 with pa4 | pa7
    · rcases nq 7 0 4 rfl qa7 with qa0 | qa4
      · rcases np 4 0 1 rfl pa4 with pa0 | pa1
        · exact clash 0 pa0 qa0
        · rcases nq 0 1 5 rfl qa0 with qa1 | qa5
          · exact clash 1 pa1 qa1
          · rcases nq 5 1 2 rfl qa5 with qa1 | qa2
            · exact clash 1 pa1 qa1
            · exact clash 2 pa2 qa2
      · exact clash 4 pa4 qa4
    · exact clash 7 pa7 qa7
  · rcases nq 7 0 4 rfl qa7 with qa0 | qa4
    · rcases np 4 0 1 rfl pa4 with pa0 | pa1
      · exact clash 0 pa0 qa0
      · rcases nq 0 1 5 rfl qa0 with qa1 | qa5
        · exact clash 1 pa1 qa1
        · rcases nq 5 1 2 rfl qa5 with qa1 | qa2
          · exact clash 1 pa1 qa1
          · exact clash 2 pa2 qa2
    · exact clash 4 pa4 qa4

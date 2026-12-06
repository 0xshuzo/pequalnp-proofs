import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25971 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [5, 7, 8], [11, 13, 15], [16, 13, 18], [21, 1, 15], [23, 24, 15], [0, 19, 10], [16, 8, 6], [26, 10, 17], [28, 19, 24], [28, 8, 20], [3, 9, 5], [13, 27, 19], [4, 20, 16], [29, 14, 13], [21, 29, 19], [18, 8, 22], [2, 29, 5]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl := by
  intro Cl hCl
  subst hCl
  intro naeL minl c hc
  refine ⟨fun i => decide (i ∈ ([[0, 2, 4, 6, 7, 9, 12], [0, 1, 2, 3, 6, 9, 10, 11, 12], [2, 4, 10, 13], [0, 1, 3, 5, 7, 8, 9, 12, 13, 14], [1, 2, 5, 8, 11, 13, 14], [0, 3, 4, 5, 9, 10, 12], [0, 1, 5, 8, 10, 11, 13, 14], [2, 5, 9, 10, 11, 12], [3, 4, 5, 10, 11, 13], [2, 3, 4, 5, 9, 10], [3, 4, 7, 10, 13, 14], [3, 5, 9, 10, 11, 12], [2, 4, 5, 10], [2, 5, 8, 10, 11, 13], [2, 4, 5, 7, 9, 12], [0, 1, 3, 5, 9, 10, 11, 14], [0, 3, 4, 5, 9, 10, 11, 12], [0, 1, 3, 5, 9, 10, 11, 12]] : List (List ℕ)).getD c []), ?_⟩
  simp only [naeL]
  revert c
  decide +kernel

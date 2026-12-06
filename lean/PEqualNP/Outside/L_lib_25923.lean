import Mathlib
import PEqualNP.Defs


theorem PEqualNP.Outside.L_lib_25923 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 14], [0, 3, 16], [18, 20, 22], [23, 7, 8], [18, 20, 24], [25, 6, 9], [19, 20, 16], [17, 14, 14], [18, 21, 12]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c
  ) := by
  intro Cl h naeL
  subst h
  refine ⟨fun n => decide (n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 11 ∨ n = 12), ?_⟩
  intro c hc
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c <;> simp only [naeL] <;> decide

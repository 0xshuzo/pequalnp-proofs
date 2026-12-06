import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25929 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c
  ) := by
  intro Cl hCl
  rw [hCl]
  refine ⟨fun n => ! decide (n = 0 ∨ n = 4 ∨ n = 11 ∨ n = 17 ∨ n = 24 ∨ n = 26 ∨ n = 28), by decide⟩

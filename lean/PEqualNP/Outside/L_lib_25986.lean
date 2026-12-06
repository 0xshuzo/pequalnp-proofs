import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25986 : (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [12, 14, 16], [14, 18, 20], [22, 16, 24], [0, 26, 24], [6, 4, 12], [26, 8, 14], [28, 30, 20], [30, 12, 24], [2, 12, 18], [6, 14, 22], [4, 22, 20], [8, 16, 32], [0, 28, 32], [0, 8, 12], [4, 30, 16], [4, 14, 32], [8, 18, 24], [6, 10, 20], [26, 30, 32]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl) := by
  intro Cl hCl
  subst hCl
  refine fun c hc => ⟨fun v => ((([[true, true, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false], [false, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, false], [false, false, true, false, true, true, true, false, false, true, false, true, false, true, true, false, false], [false, true, true, false, false, true, true, true, true, false, false, false, true, true, true, false, false], [true, false, false, true, true, false, false, true, true, true, true, false, false, false, false, true, false], [true, false, true, true, true, false, false, true, false, true, false, false, false, false, false, true, false], [true, false, true, true, false, false, false, false, true, true, true, false, true, true, false, false, false], [true, false, true, true, false, false, true, false, true, true, true, false, false, true, false, false, false], [false, true, true, false, true, false, false, true, false, false, true, false, true, true, true, false, false], [false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, true, false], [true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, false], [false, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, false], [false, false, true, false, true, false, true, false, true, false, true, false, false, true, true, false, false], [false, false, true, false, true, false, true, false, false, false, true, true, false, true, true, false, false], [false, true, true, false, false, true, true, true, false, false, false, false, true, true, true, false, false], [false, true, true, false, true, false, false, true, false, false, true, false, true, false, false, true, false], [false, true, true, true, false, false, false, true, true, false, false, false, true, true, true, false, false], [true, false, true, true, true, false, false, false, true, true, false, false, false, false, false, true, false], [true, false, false, true, false, true, true, false, true, true, false, true, false, true, true, false, false], [false, false, true, true, true, false, false, false, true, true, false, false, true, true, true, false, false], [false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, false], [true, false, true, true, false, false, false, true, true, true, false, false, true, false, true, false, false]] : List (List Bool)).getD c []).getD v false), ?_⟩
  revert hc
  revert c
  decide

import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25988 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    minl Cl
  ) := by
  intro Cl hCl
  subst hCl
  dsimp only
  intro c hc
  refine ⟨fun i => ([[false, false, false, true, false, false, true, true, false, true, false, true, true, true, false, true, false, false, true, false],
      [false, true, false, true, true, true, false, true, true, false, true, true, false, true, false, false, false, false, true, false],
      [true, false, false, true, true, false, true, true, true, true, false, false, true, false, false, true, true, false, true, false],
      [true, true, false, true, false, false, false, false, true, false, false, true, true, false, false, true, true, true, true, true],
      [true, false, false, false, false, true, false, false, true, true, true, false, false, true, true, true, false, true, false, true],
      [true, false, false, false, false, true, false, true, false, true, false, true, true, true, true, true, false, true, false, true],
      [false, true, false, true, true, false, false, true, false, false, true, true, true, true, false, true, false, false, true, false],
      [true, false, false, false, false, true, false, false, true, true, true, true, false, true, true, true, false, true, false, true],
      [false, true, false, false, true, true, false, false, true, false, true, true, false, true, false, true, false, true, true, false],
      [true, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, false, true, false],
      [true, true, false, false, true, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true],
      [true, true, false, false, true, false, false, false, true, true, false, false, false, false, true, true, true, true, false, true],
      [true, true, false, false, false, true, false, false, true, false, true, true, true, false, false, true, false, true, true, true],
      [true, false, false, true, false, false, true, true, false, true, false, true, true, false, false, true, true, false, true, false],
      [true, true, false, true, false, false, false, true, false, true, false, true, true, false, false, true, true, false, true, true],
      [true, false, false, false, false, true, false, true, false, false, true, true, false, true, true, true, false, true, false, true],
      [true, true, false, true, false, false, false, true, false, false, true, true, true, false, false, false, true, false, true, true],
      [false, true, false, true, true, false, true, false, true, false, true, false, false, false, true, false, true, true, true, false],
      [true, true, false, true, false, true, false, true, false, false, true, true, true, false, false, false, true, false, true, true],
      [true, true, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, true, true, true],
      [false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, false, false, false, true, true],
      [true, true, false, true, false, false, false, true, false, false, true, true, true, false, false, true, true, false, true, true],
      [false, true, false, true, false, false, true, true, false, false, true, true, true, true, false, false, false, false, true, false],
      [true, true, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, false, true, true],
      [true, true, false, true, false, false, false, false, true, true, false, true, true, false, false, true, true, true, false, true],
      [false, true, false, true, true, false, true, false, true, true, false, false, false, false, true, false, true, true, false, true]] : List (List Bool)).getD c [] |>.getD i false, ?_⟩
  revert c
  decide +kernel

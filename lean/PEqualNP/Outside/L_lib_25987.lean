import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25987 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]] →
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
  refine ⟨fun i => ([[false, false, false, false, true, false, true, true, true, false, true, true, false, true, false, true, false],
      [true, true, false, false, false, false, false, true, true, false, false, true, false, true, true, true, true],
      [true, true, false, false, false, true, true, true, true, false, false, true, true, false, false, true, false],
      [true, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, true],
      [true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, true, false],
      [true, false, true, false, false, true, false, true, false, false, true, false, true, true, false, true, true],
      [true, false, false, false, true, false, false, true, false, true, false, false, true, true, true, false, true],
      [true, false, true, true, false, false, false, true, false, false, true, false, false, true, true, true, true],
      [true, false, false, false, true, true, false, true, true, false, true, false, false, true, false, false, true],
      [true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, true, true],
      [true, true, false, true, false, false, true, false, true, false, false, true, true, false, false, true, false],
      [true, false, false, false, true, false, false, true, true, false, true, false, false, true, true, true, true],
      [true, true, false, true, false, false, false, false, true, false, false, true, false, true, true, true, true],
      [true, false, false, true, false, false, false, true, true, false, true, false, false, true, true, true, true],
      [true, false, false, false, true, false, false, true, true, false, true, false, false, true, true, false, true],
      [true, false, false, false, true, false, true, true, true, false, false, false, false, true, false, true, true],
      [true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, true, true],
      [true, true, false, false, false, true, false, true, true, false, false, true, true, false, false, true, true],
      [true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, true, false]] : List (List Bool)).getD c [] |>.getD i false, ?_⟩
  revert c
  decide +kernel

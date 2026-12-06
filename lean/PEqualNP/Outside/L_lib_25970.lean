import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25970 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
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
  refine ⟨fun i => ([[false, false, false, true, false, true, true, false, false, true, false, false, false, false, true, true, true, false, false, true],
      [false, false, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, false, false, true],
      [false, false, true, true, true, true, false, true, true, false, true, false, true, true, true, true, true, false, false, true],
      [false, true, true, false, true, false, false, false, true, true, true, false, false, false, false, true, true, false, true, false],
      [false, false, true, true, false, true, true, false, false, true, false, false, false, false, true, true, true, false, false, true],
      [false, false, true, true, true, true, false, false, true, false, false, true, true, true, true, true, true, false, false, true],
      [true, false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, true, false, false],
      [false, false, true, true, false, false, false, true, true, false, true, false, true, true, true, true, true, false, false, true],
      [false, false, true, true, false, false, true, true, false, true, true, false, true, false, true, true, true, true, false, false],
      [false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, true, false, false, true],
      [false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true],
      [false, false, true, true, false, false, false, false, false, true, true, false, false, false, true, true, true, false, false, true],
      [false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, true, true, false, false, true],
      [false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true],
      [false, false, true, true, false, false, false, true, false, true, true, false, true, false, true, true, true, false, false, false],
      [false, false, true, true, false, false, false, true, false, true, true, false, false, false, true, true, true, false, false, true],
      [true, false, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, false],
      [false, false, true, true, false, false, false, true, false, true, true, false, true, false, true, true, true, true, false, false],
      [false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, true, false, false, true],
      [false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, false, true],
      [false, false, true, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, true],
      [false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, false, false],
      [false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true],
      [false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true]] : List (List Bool)).getD c [] |>.getD i false, ?_⟩
  revert c
  decide +kernel

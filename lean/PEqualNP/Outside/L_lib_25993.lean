import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25993 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 0], [28, 6, 30], [24, 32, 6], [28, 18, 34], [28, 36, 14], [38, 34, 40], [28, 42, 44], [4, 26, 36], [4, 32, 46], [2, 20, 16], [2, 30, 48], [4, 50, 52], [2, 54, 40], [4, 56, 42], [0, 42, 38], [58, 6, 54], [26, 22, 52], [58, 52, 38], [8, 14, 56], [8, 60, 16], [10, 22, 62], [10, 50, 42], [8, 34, 24], [10, 64, 0], [14, 60, 48], [12, 18, 66], [12, 36, 44], [14, 54, 24], [16, 56, 18], [16, 48, 0], [62, 68, 66], [40, 32, 42], [62, 18, 44], [60, 34, 4], [62, 52, 30], [40, 48, 36], [40, 64, 58], [32, 22, 28], [44, 30, 22], [68, 46, 30], [22, 50, 0], [20, 34, 26], [30, 54, 26], [36, 42, 34], [50, 64, 46], [48, 64, 62]] →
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
  refine ⟨fun i => ([[false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, true, false, true, true, true],
      [false, true, false, false, false, false, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false, false, false, true, false, false, false, true, true, true, true, false, false],
      [false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, true, false, true, true, true],
      [false, true, false, false, false, true, false, false, true, false, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, true],
      [true, true, false, false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, true, true, false, false, false, false, false, true, false, false, true, true, true, true, false, false, false],
      [false, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, true, true, true, true, false, false, true, false, false, false, true, true, true, false, true, false, true, true, true],
      [false, true, false, true, false, false, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, false, false, false, true, false, false, false, false, true, true, true, false, false],
      [false, true, false, false, false, true, true, false, false, true, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, true, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, false, true, false, false, false, false, false, false, true, false, true],
      [false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, false, false, true, false, true, true, false, true, true, true, false, true],
      [false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, true, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, true, true, true, false, false, false, false, true, false, false, true, false, true, true, true, false, true],
      [false, true, false, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, false, false, true, true, true, true, false, true, false, true, true, true],
      [false, true, false, false, false, true, true, false, false, false, true, false, true, true, true, true, true, false, true, true, false, false, false, false, true, true, false, false, true, true, true, true, false, false, false],
      [false, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, false, false, true, true, true],
      [false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, false, true],
      [false, true, false, true, false, true, false, true, true, true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, true, true, true, false, false, false, false, false, true, false, true],
      [true, true, false, false, true, false, false, true, false, true, false, false, false, true, false, true, true, false, true, true, false, true, false, false, false, true, false, false, false, true, true, true, false, false, false],
      [false, false, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, true, false, true],
      [false, true, false, true, false, true, false, false, true, false, false, true, true, true, true, false, false, false, true, true, true, false, true, true, false, false, true, false, true, false, true, false, true, true, false],
      [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, false],
      [false, true, true, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, true],
      [false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, true, true, true, false, true, false, false, false, true, false, true],
      [false, true, false, false, false, true, false, false, true, false, false, true, true, true, true, false, false, false, true, true, true, false, false, true, false, true, false, false, true, true, true, true, false, true, false],
      [false, true, false, true, false, true, false, true, true, true, false, false, false, true, false, false, true, true, false, false, false, true, true, false, true, true, true, false, false, true, false, false, false, false, true],
      [false, true, false, true, false, false, false, true, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, false, false, true, false, false, false, false, true, true, true, false, false],
      [true, true, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, true, true, false, false, false, true, false, false, false, true, true, true, false, true, false, true, true, true],
      [false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, false, true, true, false, true, false, false, true, false, true, true, true, false, true, false, true, false, true, false, true],
      [false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, true, false, false, true, false, true, true, false, true, true, true, false, true],
      [false, true, false, false, false, true, true, false, false, false, true, false, true, false, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, true, true],
      [false, true, false, false, false, true, false, false, true, true, false, false, true, true, true, false, true, false, true, true, false, false, true, false, false, true, true, true, true, false, true, false, true, false, true],
      [false, true, false, true, false, true, false, true, false, true, false, false, false, true, false, false, true, true, true, true, false, false, true, false, false, true, true, false, true, false, true, false, true, false, true],
      [false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, true, false, false, true, false, true, true, false, true, true, true, true, true],
      [false, true, false, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, true, true, false, false, true, true, false, false, true, true, true, false, true, false, true, true, false],
      [false, true, false, false, false, true, true, false, false, false, true, true, true, false, true, false, false, false, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true],
      [false, true, false, false, true, false, false, true, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false],
      [false, true, false, true, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, true, false, true, false, false, true, true, false, true, false, false, true, false, true, false, true],
      [false, true, true, false, false, true, false, true, true, true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, false, true, false, false, false, true, false, false, true, false, true],
      [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, true, false, true, true, true, false],
      [false, true, false, false, false, true, false, false, true, false, false, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, true, true, true, false, true, false, true, true, true],
      [false, true, false, false, false, true, true, false, false, false, true, false, true, true, true, false, true, false, true, true, false, false, false, false, true, true, false, false, true, true, true, true, false, false, true],
      [false, true, false, true, false, false, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, true, false, false, true, false, true, true, false, true, true, true, true, false],
      [true, true, false, true, true, false, true, true, false, true, false, true, false, true, false, false, false, false, false, false, true, true, false, true, false, true, false, false, false, true, true, true, false, false, false],
      [false, true, false, false, false, true, true, false, false, false, true, false, false, true, true, false, true, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, true, true, false, true, false, true, false, false, false, false, true],
      [false, true, false, false, false, true, true, false, false, false, true, false, true, true, true, false, true, false, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, true],
      [false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, false, true, true, true, false, false, true, false, true, false, false, true, false, true, true, true, true, false],
      [false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false, false, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, true, false, false]] : List (List Bool)).getD c [] |>.getD i false, ?_⟩
  revert c
  decide +kernel

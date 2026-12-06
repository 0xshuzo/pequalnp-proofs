import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25979 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]] →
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
  refine ⟨fun i => ([[false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true],
      [true, false, false, false, true, false, false, false, false, false, true, true, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false],
      [true, false, false, true, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, true, false, true, false, false, true, false, true, false, true, false, false, false],
      [false, true, false, true, false, false, false, false, true, false, false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, false, false],
      [false, true, false, true, false, false, false, false, false, false, true, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false],
      [false, true, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false],
      [true, false, false, true, true, false, false, true, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, false, false, true, false, false, true, false, false, false, false, true, false, false, false],
      [false, true, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, false, true, true, false, false, false, false, false, true],
      [true, false, false, false, false, false, false, false, false, false, true, true, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false],
      [false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, true, false, true, true, true, true, true, true, false, true, false, true, false, false, false, false, true, false, false, true, false, false],
      [true, false, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, false, true, false, true, false, true, false, false, false],
      [false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, true],
      [false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, false, true, true, false, true, false, true, false, false, false, false, true, false, false, false, false, false],
      [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
      [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false],
      [true, false, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, false, true, false, false, true, false, true, false, true, false, false, false],
      [true, false, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, true, false, false, true, true, false, true, false, true, false, true, false, false, false],
      [true, false, false, true, true, false, true, true, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, false, true, false, true, false, false, true, false, true, false, false, false, false, false],
      [true, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, true, false, false, true],
      [false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false],
      [false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, true],
      [false, true, false, false, false, false, false, true, true, true, false, true, false, true, true, true, false, true, true, true, false, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, false, false, true, true, false, false, true, true, false, false, true],
      [false, true, false, false, false, false, false, true, false, true, false, true, false, true, true, true, false, true, true, true, false, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, true, true],
      [false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true],
      [false, true, false, false, false, false, false, true, true, true, false, true, false, true, true, true, false, true, true, true, false, true, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false],
      [false, true, false, true, true, true, false, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true],
      [false, true, false, true, false, false, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false],
      [false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, false, true],
      [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, false, false],
      [false, true, false, false, false, false, false, true, false, true, false, true, false, false, false, true, false, true, true, true, false, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, false],
      [true, false, false, true, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, true, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false],
      [true, false, false, true, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, false],
      [false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, true, false, false, false, false, true, false, false, true, false, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, true],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true],
      [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, true, true, false, false, true, true],
      [false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, true, true],
      [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false],
      [true, false, false, true, true, false, false, true, false, false, true, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, true, true, false, true, false],
      [false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, true, true, false, false, false, false, false, true],
      [false, true, false, false, false, true, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false],
      [true, false, false, true, true, false, false, false, false, false, true, true, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, true, true, false, true, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false],
      [false, true, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true, true, false, true, false, false, false, true, true, true, false, true, true, false],
      [true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false, true, true, false, false, false, false, true, true, true, false, false, true, true],
      [false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false],
      [false, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false],
      [false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
      [false, true, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, true, false, true, true, false, true, false, false, false, true, true, true, false, false, true, false]] : List (List Bool)).getD c [] |>.getD i false, ?_⟩
  revert c
  decide +kernel

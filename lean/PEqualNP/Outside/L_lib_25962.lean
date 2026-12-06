import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_25962 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]] →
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
  refine ⟨fun i => ([[false, false, false, false, false, false, false, false, false, false, false, false, true, true],
      [false, false, true, false, false, false, false, false, false, false, false, false, true, true],
      [true, true, false, false, false, false, false, false, false, false, false, false, true, true],
      [false, false, true, true, true, false, false, false, false, false, false, false, true, true],
      [true, false, false, false, false, false, false, false, false, false, false, false, true, true],
      [false, false, true, false, true, false, true, false, false, false, false, true, true, false],
      [false, true, false, false, false, false, false, false, false, false, false, false, true, true],
      [false, false, true, false, true, false, true, true, false, false, false, true, true, false],
      [false, false, true, false, true, false, false, false, false, false, true, true, true, false],
      [false, false, true, true, false, false, false, false, false, false, false, false, true, true],
      [false, false, true, false, true, false, false, false, false, false, false, false, true, false],
      [false, false, true, false, true, false, false, false, false, false, false, false, true, true],
      [false, false, true, false, true, false, false, false, false, false, true, false, true, false],
      [false, false, true, false, true, false, true, true, true, false, false, true, true, false],
      [false, false, true, false, true, false, false, false, false, false, false, true, true, false],
      [false, false, true, false, true, false, true, false, true, false, false, true, true, false]] : List (List Bool)).getD c [] |>.getD i false, ?_⟩
  revert c
  decide +kernel

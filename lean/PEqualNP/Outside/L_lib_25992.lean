import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25992_aux

def tab : List (List Bool) := [
  [false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, true, false, false, true],
  [false, false, true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, true, true, false, false, true, true, false],
  [false, false, true, false, true, false, true, true, true, true, false, false, true, false, false, true, false, false, true, true, false, false, true, true, false, false, false],
  [false, false, true, false, true, false, true, true, false, false, false, false, true, true, false, false, false, false, true, true, true, false, true, true, false, false, false],
  [false, false, true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true, false, false, true, true, false, false, false],
  [false, false, true, false, true, true, true, false, false, true, true, false, false, false, true, true, true, true, false, false, false, true, false, false, true, true, false],
  [false, true, false, false, false, true, false, false, true, false, true, false, true, true, true, true, true, false, false, true, false, false, true, true, true, false, true],
  [false, false, true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, false, true, true, false, true, true, false, false, true],
  [false, false, true, false, true, false, false, true, true, false, true, false, true, false, false, true, true, false, false, false, false, false, true, true, false, false, true],
  [false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true],
  [false, true, false, false, true, false, false, true, false, false, false, true, true, false, false, true, false, true, true, false, true, true, false, false, false, false, false],
  [false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, true, false, true, true, true, false, true, false, false, true, true, false],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, true, false, true, true, false, false, false, false, false, true, true, false, false, true],
  [false, false, true, false, true, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, false, false, true, true, true, true],
  [false, false, true, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, true, true, false, false, true],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, false, true, true, false, true, false, false, false, true, false, true, false, false, true],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, true, true, true, false, false, true],
  [false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true, true, false],
  [false, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, true, true, true, false, true, true, false, false, false],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false, true, true, false, false, true],
  [false, false, true, false, true, false, true, true, false, true, false, false, false, false, false, true, false, true, true, false, true, true, false, false, false, false, false],
  [false, true, true, false, false, true, false, false, true, true, true, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true],
  [false, false, true, false, true, false, false, true, true, false, true, false, true, false, false, true, true, false, false, true, false, false, true, true, false, false, true],
  [false, false, true, false, false, true, true, false, true, true, true, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true],
  [false, false, true, false, true, false, false, false, true, false, true, false, true, false, false, true, true, false, false, true, false, false, true, true, false, false, true],
  [false, true, false, false, false, true, false, false, true, false, true, true, true, false, true, true, true, true, false, false, false, true, false, false, true, true, true],
  [false, false, true, false, true, true, true, false, false, true, true, false, false, false, false, true, true, true, false, false, false, true, false, false, true, true, false],
  [false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, true, false, true, true, true, true, true, false, false, true, true, false],
  [false, false, true, false, false, true, true, false, true, true, true, false, false, false, true, true, true, true, false, false, false, false, false, true, true, true, true],
  [false, false, true, true, true, false, true, false, false, false, true, false, false, true, false, false, false, false, true, true, true, false, true, true, true, true, false],
  [false, true, false, false, true, false, false, true, false, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, false],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, false, true, true, true, false, false, false, false, true, false, true, false, false, true],
  [false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, true, true, true, true, false, false, true, true, false],
  [false, true, false, false, false, true, false, false, true, false, true, true, true, false, true, true, true, false, false, false, false, false, true, true, true, false, true],
  [false, false, true, false, true, false, false, true, true, true, false, false, true, false, false, true, false, false, true, true, false, false, true, true, false, false, true],
  [false, false, true, false, true, false, false, true, true, true, false, false, true, false, false, true, false, false, true, true, false, false, true, true, false, false, false],
  [false, false, true, false, true, false, false, true, false, false, false, true, true, false, true, true, true, false, false, false, false, true, false, true, true, false, true]]

def asg (c : ℕ) : ℕ → Bool := fun v => (tab.getD c []).getD v false

end PEqualNP.Outside.L_lib_25992_aux

theorem PEqualNP.Outside.L_lib_25992 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]] →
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
  have hc' : c < 37 := by simpa using hc
  interval_cases c
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 0, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 1, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 2, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 3, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 4, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 5, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 6, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 7, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 8, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 9, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 10, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 11, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 12, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 13, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 14, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 15, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 16, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 17, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 18, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 19, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 20, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 21, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 22, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 23, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 24, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 25, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 26, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 27, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 28, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 29, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 30, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 31, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 32, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 33, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 34, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 35, by decide⟩
  · exact ⟨PEqualNP.Outside.L_lib_25992_aux.asg 36, by decide⟩

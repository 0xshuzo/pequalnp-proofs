import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25941 : (∀ (Cl : List (List ℕ)),
  Cl = [[6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c) := by
  intro Cl hCl
  subst hCl
  intro naeL
  refine ⟨fun n => ([false, false, true, true, false, false, true, true, true, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, false, false, true, true] : List Bool).getD n false, ?_⟩
  intro c hc
  have hc' : c < 33 := by simpa using hc
  interval_cases c
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25974 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  minl Cl := by
  intro Cl hCl naeL minl
  subst hCl
  intro c hc
  simp only [List.length_cons, List.length_nil] at hc
  interval_cases c
  · exact ⟨fun v => [false, false, true, true, false, false, true, true, false, false, true, false, true, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, true, false, false, true, true, true, false, true, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, true, false, false, true, true, true, false, true, false, true, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, true, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, true, false, false, true, true, true, false, true, false, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, true, true, true, false, false, true, true, false, false, true, false, true, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [true, false, false, true, false, false, false, true, true, true, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, false, true, false, true, true, false, false, true, false, true, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, true, true, true, true, false, true, false, true, false, false, true, false, true, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [true, false, true, true, false, false, true, true, false, false, true, false, true, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false].getD v false, by decide⟩
  · exact ⟨fun v => [false, false, false, true, false, false, true, true, true, false, false, true, false, false, false, false, false].getD v false, by decide⟩

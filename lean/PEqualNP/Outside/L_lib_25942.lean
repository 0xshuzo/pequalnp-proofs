import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25942 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c
  ) := by
  intro Cl hCl
  subst Cl
  dsimp only
  refine ⟨(fun n => decide (n ∈ [0, 2, 6, 7, 10, 12, 14, 15, 16, 18, 19, 23, 28])), ?_⟩
  intro c hc
  have h : c < 38 := hc
  interval_cases c
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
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
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩
  · exact ⟨0, by decide, 2, by decide, by decide⟩
  · exact ⟨0, by decide, 1, by decide, by decide⟩

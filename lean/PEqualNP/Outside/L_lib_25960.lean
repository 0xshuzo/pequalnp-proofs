import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25960 : ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [0, 6, 8], [0, 10, 12], [2, 6, 10], [2, 8, 12], [4, 6, 12], [4, 8, 10]] →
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
  · exact ⟨fun i => decide (i ∈ ([0, 1, 2] : List ℕ)), by decide⟩
  · exact ⟨fun i => decide (i ∈ ([0, 3, 4] : List ℕ)), by decide⟩
  · exact ⟨fun i => decide (i ∈ ([1, 2, 3] : List ℕ)), by decide⟩
  · exact ⟨fun i => decide (i ∈ ([0, 2, 4] : List ℕ)), by decide⟩
  · exact ⟨fun i => decide (i ∈ ([0, 2, 3] : List ℕ)), by decide⟩
  · exact ⟨fun i => decide (i ∈ ([0, 1, 4] : List ℕ)), by decide⟩
  · exact ⟨fun i => decide (i ∈ ([0, 1, 3] : List ℕ)), by decide⟩

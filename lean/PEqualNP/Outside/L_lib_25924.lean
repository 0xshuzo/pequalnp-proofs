import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25924 : ∀ (Cl : List (List ℕ)),
  Cl = [[2, 4, 10], [6, 8, 14], [10, 12, 18], [14, 16, 22], [0, 18, 20], [2, 20, 22], [4, 22, 24], [0, 6, 24], [0, 4, 14], [2, 6, 16], [4, 8, 18], [6, 10, 20], [8, 12, 22], [10, 14, 24], [0, 12, 16], [2, 14, 18], [4, 16, 20], [6, 18, 22], [8, 20, 24], [0, 10, 22], [2, 12, 24]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  refine ⟨fun v => v / 2 % 2 == 1, ?_⟩
  decide +kernel


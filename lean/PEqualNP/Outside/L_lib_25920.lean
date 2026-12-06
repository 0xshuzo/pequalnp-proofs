import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25920 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 6, 8], [0, 10, 12], [2, 6, 10], [2, 8, 12], [4, 6, 12], [4, 8, 10]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [true, true, true, true, false, false, false].getD v false, ?_⟩
  decide +kernel

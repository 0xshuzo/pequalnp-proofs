import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25919 :
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [0, 3, 4], [1, 2, 4]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [false, false, false].getD v false, ?_⟩
  decide +kernel

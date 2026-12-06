import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25930 :
∀ (Cl : List (List ℕ)),
  Cl = [[2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 40], [43, 44, 38], [42, 45, 41], [42, 44, 46], [43, 45, 48], [51, 52, 46], [50, 53, 49], [50, 52, 54], [51, 53, 56], [59, 60, 54], [58, 61, 57], [58, 60, 62], [59, 61, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl naeL
  subst hCl
  simp only [naeL]
  refine ⟨fun v => [false, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, false].getD v false, ?_⟩
  decide +kernel

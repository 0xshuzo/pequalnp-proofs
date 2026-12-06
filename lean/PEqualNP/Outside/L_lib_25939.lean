import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25939 : (∀ (Cl : List (List ℕ)),
  Cl = [[7, 3, 8], [11, 12, 15], [16, 5, 18], [15, 20, 22], [25, 12, 1], [14, 4, 16], [21, 1, 27], [25, 12, 27], [21, 7, 19], [0, 14, 3], [15, 3, 6], [8, 29, 30], [13, 23, 4], [30, 33, 18], [35, 22, 37], [37, 34, 10], [34, 18, 17], [10, 24, 32], [31, 15, 36], [29, 3, 9], [24, 39, 6], [39, 30, 9]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c) := by
  intro Cl hCl
  subst hCl
  exact ⟨fun v => match v with | 0 | 1 | 2 | 5 | 6 | 9 | 12 => true | _ => false, by decide⟩

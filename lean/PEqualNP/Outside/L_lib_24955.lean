import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24955 : (
  ∀ (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool),
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a c = true ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v)))) →
    ∀ (m : ℕ) (g : Fin n → Fin m) (i : ℕ), i < len → (∀ u v, D i u v = true → g u ≠ g v) →
      ∃ j, j ≤ i ∧ (∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D j (f x) (f y) = true) ∧
        ∀ u v, D j u v = true → g u ≠ g v
  ) := by
  intro n len D h m g i hi hprop
  have key : ∀ i, i < len → (∀ u v, D i u v = true → g u ≠ g v) →
      ∃ j, j ≤ i ∧ (∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D j (f x) (f y) = true) ∧
        ∀ u v, D j u v = true → g u ≠ g v := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hprop
      rcases h i hi with hbase | ⟨i1, i2, hi1, hi2, a, b, c, hac, e1, e2⟩
      · exact ⟨i, le_rfl, hbase, hprop⟩
      · have gac : g a ≠ g c := hprop a c hac
        by_cases hba : g b = g a
        · have proper : ∀ u v, D i2 u v = true → g u ≠ g v := by
            intro u v huv
            have e2' : ∀ u v, D i2 u v = if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v :=
              fun u v => by rw [e2]
            rw [e2' u v] at huv
            by_cases hbc : (u = b ∧ v = c) ∨ (u = c ∧ v = b)
            · rw [if_pos hbc] at huv
              rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact fun hcon => gac (hba.symm.trans hcon)
              · exact fun hcon => gac (hba.symm.trans hcon.symm)
            · rw [if_neg hbc] at huv
              exact hprop u v huv
          obtain ⟨j, hj, hbase, hpropj⟩ := ih i2 hi2 (hi2.trans hi) proper
          exact ⟨j, hj.trans hi2.le, hbase, hpropj⟩
        · have proper : ∀ u v, D i1 u v = true → g u ≠ g v := by
            intro u v huv
            have e1' : ∀ u v, D i1 u v = if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v :=
              fun u v => by rw [e1]
            rw [e1' u v] at huv
            by_cases hab : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
            · rw [if_pos hab] at huv
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact fun hcon => hba hcon.symm
              · exact fun hcon => hba hcon
            · rw [if_neg hab] at huv
              exact hprop u v huv
          obtain ⟨j, hj, hbase, hpropj⟩ := ih i1 hi1 (hi1.trans hi) proper
          exact ⟨j, hj.trans hi1.le, hbase, hpropj⟩
  exact key i hi hprop

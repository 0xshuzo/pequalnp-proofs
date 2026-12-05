import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25012 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c : Fin n → Fin 3),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    adj a b = true →
    (∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    c a = c b ∧ ∀ k : Fin 3, k ≠ c a →
      (∃ y, adj a y = true ∧ c y = k) ∧ (∃ y, adj b y = true ∧ c y = k)
  ) := by
  intro n adj a b c hsym hirr hnc hab hc
  have h1 : c a = c b := by
    by_contra h
    apply hnc
    refine ⟨c, fun u v huv => ?_⟩
    by_cases e1 : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := e1; exact h
    by_cases e2 : u = b ∧ v = a
    · obtain ⟨rfl, rfl⟩ := e2; exact Ne.symm h
    exact hc u v huv e1 e2
  have key : ∀ x, (x = a ∨ x = b) → ∀ k : Fin 3, k ≠ c x →
      ∃ y, adj x y = true ∧ c y = k := by
    intro x hx k hk
    by_contra hno
    push Not at hno
    apply hnc
    refine ⟨Function.update c x k, fun u v huv => ?_⟩
    by_cases hu : u = x
    · subst hu
      by_cases hv : v = u
      · subst hv; simp [hirr] at huv
      rw [Function.update_self, Function.update_of_ne hv]
      exact fun h => hno v huv h.symm
    · by_cases hv : v = x
      · subst hv
        rw [Function.update_self, Function.update_of_ne hu]
        exact hno u (by rw [hsym]; exact huv)
      · rw [Function.update_of_ne hu, Function.update_of_ne hv]
        apply hc u v huv
        · rintro ⟨rfl, rfl⟩
          rcases hx with rfl | rfl <;> simp_all
        · rintro ⟨rfl, rfl⟩
          rcases hx with rfl | rfl <;> simp_all
  refine ⟨h1, fun k hk => ⟨key a (Or.inl rfl) k hk, key b (Or.inr rfl) k (h1 ▸ hk)⟩⟩

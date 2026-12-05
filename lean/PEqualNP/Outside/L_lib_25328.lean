import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25328 :
∀ (n : ℕ) (p : Fin n → Fin n) (a b : Fin n),
  (∀ u, p (p u) = p u) →
  let p2 : Fin n → Fin n := fun u => if p u = p b then p a else p u
  ((∀ u, p2 (p2 u) = p2 u) ∧ p2 a = p2 b) := by
  intro n p a b hp p2
  have key : ∀ u, p2 u = (if p u = p b then p a else p u) := fun u => rfl
  constructor
  · intro u
    by_cases h : p u = p b
    · rw [key u, if_pos h, key (p a), hp a]
      exact ite_self (p a)
    · rw [key u, if_neg h, key (p u), hp u, if_neg h]
  · rw [key a, key b, if_pos (rfl : p b = p b)]
    exact ite_self (p a)

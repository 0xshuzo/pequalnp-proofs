import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25326 :
∀ (n k : ℕ) (D : Fin n → Fin n → Bool) (p : Fin n → Fin n) (a b : Fin n) (col : Fin n → Fin k),
  (∀ u v, D u v = true → col (p u) ≠ col (p v)) → col (p a) = col (p b) →
  ∀ u v, D u v = true →
    col (if p u = p b then p a else p u) ≠ col (if p v = p b then p a else p v) := by
  intro n k D p a b col hfit hab
  have hp : ∀ u, col (if p u = p b then p a else p u) = col (p u) := by
    intro u
    split_ifs with h
    · rw [hab, h]
    · rfl
  intro u v huv
  rw [hp u, hp v]
  exact hfit u v huv

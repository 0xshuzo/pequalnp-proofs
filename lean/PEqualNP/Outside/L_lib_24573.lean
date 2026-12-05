import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24573

theorem H1 : ∀ a b p q : Fin 3, a ≠ b → Equiv.swap a b p = q →
    ¬(p = a ∧ q = b) ∧ ¬(p = b ∧ q = a) → p = q := by
  decide

theorem H2 : ∀ a b p q : Fin 3, a ≠ b → (Equiv.swap a b p = q → p = q) →
    ¬(p = a ∧ q = b) ∧ ¬(p = b ∧ q = a) := by
  decide

end PEqualNP.Outside.L_lib_24573

theorem PEqualNP.Outside.L_lib_24573 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (a b : Fin 3) (K : Finset (Fin n)),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    a ≠ b →
    ((∀ x y, adj x y = true →
        (if x ∈ K then Equiv.swap a b (c x) else c x) = (if y ∈ K then Equiv.swap a b (c y) else c y) →
        c x = c y) ↔
     (∀ x y, x ∈ K → y ∉ K → adj x y = true →
        ¬(c x = a ∧ c y = b) ∧ ¬(c x = b ∧ c y = a)))
  ) := by
  intro n adj c a b K hsym _ hab
  constructor
  · intro h x y hx hy hxy
    have := h x y hxy
    simp only [hx, hy, if_true, if_false] at this
    exact PEqualNP.Outside.L_lib_24573.H2 a b (c x) (c y) hab this
  · intro h x y hxy heq
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp only [hx, hy, if_true, if_false] at heq
    · exact (Equiv.swap a b).injective heq
    · exact PEqualNP.Outside.L_lib_24573.H1 a b (c x) (c y) hab heq (h x y hx hy hxy)
    · have hyx : adj y x = true := by rw [hsym]; exact hxy
      exact (PEqualNP.Outside.L_lib_24573.H1 a b (c y) (c x) hab heq.symm (h y x hy hx hyx)).symm
    · exact heq

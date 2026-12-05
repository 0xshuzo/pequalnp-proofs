import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24884 : (
  ∀ n a b c e : ℕ, a < n → b < n → c < n → e < n →
    ((n - 1 - c) * n + (n - 1 - e) = (n - 1 - a) * n + (n - 1 - b) + 1 ↔
      (a = c + 1 ∧ b = 0 ∧ e = n - 1) ∨ (a = c ∧ b = e + 1))
  ) := by
  intro n a b c e ha hb hc he
  have key : ∀ x y : ℕ, y < n → (x * n + y) / n = x ∧ (x * n + y) % n = y := fun x y hy => by
    have hn : 0 < n := by omega
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  constructor
  · intro h
    rcases Nat.lt_or_ge (n - 1 - b + 1) n with hB | hB
    · have h1 := key (n - 1 - c) (n - 1 - e) (by omega)
      have h2 := key (n - 1 - a) (n - 1 - b + 1) hB
      rw [h, Nat.add_assoc] at h1
      right; constructor
      · have := h1.1.symm.trans h2.1; omega
      · have := h1.2.symm.trans h2.2; omega
    · have hb0 : n - 1 - b + 1 = n := by omega
      have h1 := key (n - 1 - c) (n - 1 - e) (by omega)
      have h2 := key (n - 1 - a + 1) 0 (by omega)
      have e2 : (n - 1 - a) * n + (n - 1 - b) + 1 = (n - 1 - a + 1) * n + 0 := by
        rw [Nat.add_assoc, hb0, Nat.add_mul, Nat.one_mul, Nat.add_zero]
      rw [h, e2] at h1
      left
      have x1 := h1.1.symm.trans h2.1
      have x2 := h1.2.symm.trans h2.2
      refine ⟨by omega, by omega, by omega⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have e1 : n - 1 - c = n - 1 - (c + 1) + 1 := by omega
      rw [e1, Nat.add_mul, Nat.one_mul]
      generalize (n - 1 - (c + 1)) * n = K
      omega
    · generalize (n - 1 - a) * n = K
      omega

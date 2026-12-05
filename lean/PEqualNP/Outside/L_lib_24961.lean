import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24961_aux

theorem fin3_key (w x y z : Fin 3) (hx : x ≠ w) (hy : y ≠ w) (hz : z ≠ w) (hxy : x ≠ y) :
    (y = z ↔ ¬ x = z) := by
  revert w x y z; decide

theorem odd_cycle_two (N : ℕ) (hN : N % 2 = 1) (f : Fin N → Fin 3) (w : Fin 3)
    (hw : ∀ u, f u ≠ w)
    (hp : ∀ u v : Fin N, (u.val + 1) % N = v.val → f u ≠ f v) : False := by
  have hpos : 0 < N := by omega
  have key : ∀ i (hi : i < N), (f ⟨i, hi⟩ = f ⟨0, hpos⟩ ↔ i % 2 = 0) := by
    intro i
    induction i with
    | zero => intro hi; simp
    | succ k ih =>
      intro hi
      have hk : k < N := by omega
      have e : f ⟨k, hk⟩ ≠ f ⟨k + 1, hi⟩ := by
        apply hp
        simp only
        exact Nat.mod_eq_of_lt hi
      rw [fin3_key w _ _ _ (hw _) (hw _) (hw _) e, ih hk]
      omega
  have h1 : N - 1 < N := by omega
  have h2 := (key (N - 1) h1).2 (by omega)
  apply hp ⟨N - 1, h1⟩ ⟨0, hpos⟩ _ h2
  simp only
  rw [Nat.sub_add_cancel (by omega), Nat.mod_self]

end PEqualNP.Outside.L_lib_24961_aux

theorem PEqualNP.Outside.L_lib_24961 : (
  ∀ (j : ℕ),
    ¬ ∃ (c : Fin (2 * j + 3) → Fin 3) (s : Fin (2 * j + 3) → Fin 3) (w : Fin 3),
      (∀ u v : Fin (2 * j + 3), (u.val + 1) % (2 * j + 3) = v.val → c u ≠ c v) ∧
      (∀ u v : Fin (2 * j + 3), ((u.val + 1) % (2 * j + 3) = v.val ∨ (v.val + 1) % (2 * j + 3) = u.val) → s u ≠ c v) ∧
      (∀ u, s u ≠ w)
  ) := by
  rintro j ⟨c, s, w, h1, h2, h3⟩
  apply PEqualNP.Outside.L_lib_24961_aux.odd_cycle_two (2 * j + 3) (by omega)
    (fun u => if c u = w then s u else c u) w
  · intro u
    split_ifs with h
    · exact h3 u
    · exact h
  · intro u v huv
    split_ifs with hu hv hv
    · exact absurd (hu.trans hv.symm) (h1 u v huv)
    · intro e; exact h2 u v (Or.inl huv) e
    · intro e; exact h2 v u (Or.inr huv) e.symm
    · exact h1 u v huv

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25277 :
  ∀ n k : ℕ,
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k => ∀ u v : Fin (n + 1), v.val = (u.val + 1) % (n + 1) → c u ≠ c v).card =
    (Finset.univ.filter fun c : Fin (n + 1) → Fin k => (∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v) ∧ c (Fin.last n) ≠ c 0).card := by
  intro n k
  congr 1
  apply Finset.filter_congr
  intro c _
  constructor
  · intro h
    refine ⟨fun u v huv => h u v (by
      have := v.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega), ?_⟩
    exact h (Fin.last n) 0 (by simp)
  · rintro ⟨h1, h2⟩ u v huv
    have hu := u.isLt
    have hv := v.isLt
    by_cases hlt : u.val + 1 < n + 1
    · rw [Nat.mod_eq_of_lt hlt] at huv
      exact h1 u v huv.symm
    · have hun : u.val = n := by omega
      have hu' : u = Fin.last n := Fin.ext (by simp [hun])
      have hv0 : v.val = 0 := by
        rw [huv, show u.val + 1 = n + 1 by omega, Nat.mod_self]
      have hv' : v = 0 := Fin.ext (by simp [hv0])
      rw [hu', hv']
      exact h2

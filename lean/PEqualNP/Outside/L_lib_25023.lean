import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25023 : (∀ n : ℕ, 2 ≤ n → ∃ c : Fin n → Fin 3,
  ∀ u v : Fin n, (u.val + 1) % n = v.val → c u ≠ c v) := by
  intro n hn
  refine ⟨fun u => if u.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
      else (⟨u.val % 2, by omega⟩ : Fin 3), fun u v hv => ?_⟩
  have hvn : v.val < n := v.isLt
  have hun : u.val < n := u.isLt
  by_cases hlast : u.val = n - 1
  · have hu1 : u.val + 1 = n := by omega
    have hv0 : v.val = 0 := by
      rw [hu1, Nat.mod_self] at hv
      omega
    have e1 : (if u.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
        else (⟨u.val % 2, by omega⟩ : Fin 3)) = (⟨2, by omega⟩ : Fin 3) := if_pos hlast
    have h0 : ¬(v.val = n - 1) := by omega
    have e2 : (if v.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
        else (⟨v.val % 2, by omega⟩ : Fin 3)) = (⟨v.val % 2, by omega⟩ : Fin 3) :=
      if_neg h0
    intro hab
    exact Fin.ne_of_val_ne (show (2 : ℕ) ≠ v.val % 2 by omega)
      (e1.symm.trans (hab.trans e2))
  · have hlt1 : u.val + 1 < n := by omega
    have hv1 : v.val = u.val + 1 := by
      rw [Nat.mod_eq_of_lt hlt1] at hv
      omega
    by_cases hlastv : v.val = n - 1
    · have e1 : (if u.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
        else (⟨u.val % 2, by omega⟩ : Fin 3)) = (⟨u.val % 2, by omega⟩ : Fin 3) := if_neg hlast
      have e2 : (if v.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
        else (⟨v.val % 2, by omega⟩ : Fin 3)) = (⟨2, by omega⟩ : Fin 3) := if_pos hlastv
      intro hab
      exact Fin.ne_of_val_ne (show u.val % 2 ≠ 2 by omega)
        (e1.symm.trans (hab.trans e2))
    · have e1 : (if u.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
        else (⟨u.val % 2, by omega⟩ : Fin 3)) = (⟨u.val % 2, by omega⟩ : Fin 3) := if_neg hlast
      have e2 : (if v.val = n - 1 then (⟨2, by omega⟩ : Fin 3)
        else (⟨v.val % 2, by omega⟩ : Fin 3)) = (⟨v.val % 2, by omega⟩ : Fin 3) := if_neg hlastv
      intro hab
      refine Fin.ne_of_val_ne ?_ (e1.symm.trans (hab.trans e2))
      show u.val % 2 ≠ v.val % 2
      rw [hv1]
      omega

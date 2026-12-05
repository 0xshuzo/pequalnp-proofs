import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25068_aux

theorem main :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    (∀ k : Fin 3, ∃ v, c v = k) →
    ∀ (v : Fin s) (k : Fin 3), k ≠ c v → ∃ w, Adj v w ∧ c w = k := by
  intro s Adj hsym c hc huniq hall v k hk
  by_contra hno
  push_neg at hno
  have hprop : ∀ x y, Adj x y → Function.update c v k x ≠ Function.update c v k y := by
    intro x y hxy
    rw [Function.update_apply, Function.update_apply]
    by_cases hx : x = v <;> by_cases hy : y = v
    · rw [hx, hy] at hxy
      exact absurd rfl (hc v v hxy)
    · rw [if_pos hx, if_neg hy]
      exact fun h => hno y (hx ▸ hxy) h.symm
    · rw [if_neg hx, if_pos hy]
      exact fun h => hno x (hsym x v (hy ▸ hxy)) h
    · rw [if_neg hx, if_neg hy]
      exact hc x y hxy
  obtain ⟨π, hπ⟩ := huniq _ hprop
  obtain ⟨u, hu⟩ := hall k
  have huv : u ≠ v := fun h => hk (by rw [← hu, h])
  have e1 := hπ u
  rw [Function.update_apply, if_neg huv, hu] at e1
  have e2 := hπ v
  rw [Function.update_apply, if_pos rfl] at e2
  exact hk (π.injective (e2.symm.trans e1)).symm

end PEqualNP.Outside.L_lib_25068_aux

theorem PEqualNP.Outside.L_lib_25068 :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    (∀ k : Fin 3, ∃ v, c v = k) →
    ∀ (v : Fin s) (k : Fin 3), k ≠ c v → ∃ w, Adj v w ∧ c w = k := by
  exact PEqualNP.Outside.L_lib_25068_aux.main

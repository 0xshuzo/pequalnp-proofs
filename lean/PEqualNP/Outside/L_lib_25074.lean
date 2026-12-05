import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25074_aux

theorem main :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    ∀ v x y : Fin s, (∀ w, Adj v w → (w = x ∨ w = y)) →
    ∀ c' : Fin s → Fin 3, (∀ a b, a ≠ v → b ≠ v → Adj a b → c' a ≠ c' b) →
    ∃ π : Equiv.Perm (Fin 3), ∀ w, w ≠ v → c' w = π (c w) := by
  intro s Adj hsym c hc huniq v x y hv c' hc'
  obtain ⟨col, hcx, hcy⟩ : ∃ col : Fin 3, col ≠ c' x ∧ col ≠ c' y := by
    have : ∀ a b : Fin 3, ∃ col : Fin 3, col ≠ a ∧ col ≠ b := by decide
    exact this _ _
  have hvv : ¬ Adj v v := fun h => hc v v h rfl
  have hprop : ∀ a b, Adj a b → Function.update c' v col a ≠ Function.update c' v col b := by
    intro a b hab
    rw [Function.update_apply, Function.update_apply]
    by_cases ha : a = v <;> by_cases hb : b = v
    · rw [ha, hb] at hab
      exact absurd hab hvv
    · rw [if_pos ha, if_neg hb]
      rcases hv b (ha ▸ hab) with h | h
      · rw [h]; exact hcx
      · rw [h]; exact hcy
    · rw [if_neg ha, if_pos hb]
      rcases hv a (hsym a v (hb ▸ hab)) with h | h
      · rw [h]; exact fun e => hcx e.symm
      · rw [h]; exact fun e => hcy e.symm
    · rw [if_neg ha, if_neg hb]
      exact hc' a b ha hb hab
  obtain ⟨π, hπ⟩ := huniq _ hprop
  exact ⟨π, fun w hw => by rw [← hπ w, Function.update_apply, if_neg hw]⟩

end PEqualNP.Outside.L_lib_25074_aux

theorem PEqualNP.Outside.L_lib_25074 :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    ∀ v x y : Fin s, (∀ w, Adj v w → (w = x ∨ w = y)) →
    ∀ c' : Fin s → Fin 3, (∀ a b, a ≠ v → b ≠ v → Adj a b → c' a ≠ c' b) →
    ∃ π : Equiv.Perm (Fin 3), ∀ w, w ≠ v → c' w = π (c w) := by
  exact PEqualNP.Outside.L_lib_25074_aux.main

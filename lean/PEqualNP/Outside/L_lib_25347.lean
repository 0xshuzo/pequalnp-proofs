import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25347 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    (¬ ∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) →
    ¬ ∃ c' : Fin n → Fin k, ∀ x y, adjQ x y → c' x ≠ c' y := by
  intro n k adj a b
  dsimp only
  rintro hno ⟨c', hc'⟩
  exact hno ⟨fun u => c' (if u = b then a else u), fun u v huv => hc' _ _ ⟨u, v, rfl, rfl, huv⟩⟩

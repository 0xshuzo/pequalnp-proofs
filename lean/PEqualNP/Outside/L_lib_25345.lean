import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25345 :
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c : Fin n → Fin k),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    (∀ u v, adj u v = true → c u ≠ c v) → c a = c b →
    ∀ x y, adjQ x y → c x ≠ c y := by
  intro n k adj a b c
  dsimp only
  rintro hc hab x y ⟨u, v, rfl, rfl, huv⟩
  have key : ∀ w, c (if w = b then a else w) = c w := by
    intro w
    split_ifs with h
    · rw [h]
      exact hab
    · rfl
  rw [key, key]
  exact hc u v huv

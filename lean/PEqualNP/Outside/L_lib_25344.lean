import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25344 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n) (c' : Fin n → Fin k),
  let q : Fin n → Fin n := fun x => if x = b then a else x
  let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
  (∀ x y, adjQ x y → c' x ≠ c' y) →
  ((∀ u v, adj u v = true → c' (q u) ≠ c' (q v)) ∧ c' (q a) = c' (q b)) := by
  intro n k adj a b c' q adjQ h
  refine ⟨fun u v huv => h (q u) (q v) ⟨u, v, rfl, rfl, huv⟩, ?_⟩
  have hb : q b = a := by simp [q]
  have ha : q a = a := by
    simp only [q]
    split_ifs with hab
    · exact rfl
    · rfl
  rw [ha, hb]

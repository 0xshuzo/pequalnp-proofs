import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24622 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    let q : Fin n → Fin n := fun x => if x = b then a else x
    let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
    ((∃ c' : Fin n → Fin 3, ∀ x y, adjQ x y → c' x ≠ c' y) ↔
     (∃ c : Fin n → Fin 3, (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b))
  ) := by
  intro n adj a b q adjQ
  have key : ∀ (c : Fin n → Fin 3), c a = c b → ∀ w, c (q w) = c w := by
    intro c hab w
    simp only [q]
    split_ifs with h
    · subst h; exact hab
    · rfl
  have qa : q a = q b := by
    simp only [q]
    split_ifs <;> rfl
  constructor
  · rintro ⟨c', hc'⟩
    refine ⟨fun u => c' (q u), fun u v huv => hc' _ _ ⟨u, v, rfl, rfl, huv⟩, ?_⟩
    simp only [qa]
  · rintro ⟨c, hc, hab⟩
    refine ⟨c, ?_⟩
    rintro x y ⟨u, v, rfl, rfl, huv⟩
    rw [key c hab, key c hab]
    exact hc u v huv

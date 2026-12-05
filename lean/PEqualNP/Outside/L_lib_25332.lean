import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25332_aux

theorem main :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b c d : Fin n), b ≠ c → b ≠ d → a ≠ d →
    let q1 : Fin n → Fin n := fun x => if x = b then a else x
    let q2 : Fin n → Fin n := fun x => if x = d then c else x
    let A1 : Fin n → Fin n → Prop := fun s t => ∃ u v : Fin n, q1 u = s ∧ q1 v = t ∧ adj u v = true
    let A2 : Fin n → Fin n → Prop := fun s t => ∃ u v : Fin n, q2 u = s ∧ q2 v = t ∧ adj u v = true
    ∀ x y : Fin n, (∃ s t : Fin n, q2 s = x ∧ q2 t = y ∧ A1 s t) ↔ (∃ s t : Fin n, q1 s = x ∧ q1 t = y ∧ A2 s t) := by
  intro n adj a b c d hbc hbd had q1 q2 A1 A2
  have e1 : ∀ x, q1 x = if x = b then a else x := fun x => rfl
  have e2 : ∀ x, q2 x = if x = d then c else x := fun x => rfl
  have comm : ∀ x, q2 (q1 x) = q1 (q2 x) := by
    intro x
    by_cases hxb : x = b
    · have hxd : ¬ x = d := by rw [hxb]; exact hbd
      rw [e1 x, if_pos hxb, e2 a, if_neg had, e2 x, if_neg hxd, e1 x, if_pos hxb]
    · by_cases hxd : x = d
      · have hcb : ¬ c = b := fun h => hbc h.symm
        rw [e1 x, if_neg hxb, e2 x, if_pos hxd, e1 c, if_neg hcb]
      · rw [e1 x, if_neg hxb, e2 x, if_neg hxd, e1 x, if_neg hxb]
  simp only [A1, A2]
  intro x y
  constructor
  · rintro ⟨s, t, hs, ht, u, v, hu, hv, huv⟩
    refine ⟨q2 u, q2 v, ?_, ?_, u, v, rfl, rfl, huv⟩
    · rw [← comm u, hu, hs]
    · rw [← comm v, hv, ht]
  · rintro ⟨s, t, hs, ht, u, v, hu, hv, huv⟩
    refine ⟨q1 u, q1 v, ?_, ?_, u, v, rfl, rfl, huv⟩
    · rw [comm u, hu, hs]
    · rw [comm v, hv, ht]

end PEqualNP.Outside.L_lib_25332_aux

theorem PEqualNP.Outside.L_lib_25332 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b c d : Fin n), b ≠ c → b ≠ d → a ≠ d →
    let q1 : Fin n → Fin n := fun x => if x = b then a else x
    let q2 : Fin n → Fin n := fun x => if x = d then c else x
    let A1 : Fin n → Fin n → Prop := fun s t => ∃ u v : Fin n, q1 u = s ∧ q1 v = t ∧ adj u v = true
    let A2 : Fin n → Fin n → Prop := fun s t => ∃ u v : Fin n, q2 u = s ∧ q2 v = t ∧ adj u v = true
    ∀ x y : Fin n, (∃ s t : Fin n, q2 s = x ∧ q2 t = y ∧ A1 s t) ↔ (∃ s t : Fin n, q1 s = x ∧ q1 t = y ∧ A2 s t) := by
  exact PEqualNP.Outside.L_lib_25332_aux.main

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25323 :
  ∀ (n : ℕ) (a b c d : Fin n), b ≠ c → b ≠ d → a ≠ d →
    let q1 : Fin n → Fin n := fun x => if x = b then a else x
    let q2 : Fin n → Fin n := fun x => if x = d then c else x
    ∀ x, q1 (q2 x) = q2 (q1 x) := by
  intro n a b c d hbc hbd had
  dsimp only
  intro x
  by_cases hxb : x = b <;> by_cases hxd : x = d
  · exact absurd (hxb.symm.trans hxd) hbd
  · rw [if_neg hxd, if_pos hxb, if_neg had]
  · rw [if_neg hxb, if_pos hxd, if_neg (Ne.symm hbc)]
  · rw [if_neg hxb, if_neg hxd, if_neg hxb]

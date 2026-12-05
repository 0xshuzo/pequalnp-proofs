import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24977_aux

open PEqualNP.UniformTemplate

theorem fold_bit (p : ℕ → Bool) (t : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (l.foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) acc).testBit t
      = (acc.testBit t || (decide (t ∈ l) && p t)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hx : t = x
    · subst hx
      cases hp : p t <;> simp [hp, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hx' : x ≠ t := Ne.symm hx
      cases hp : p x <;> simp [hp, hx, hx', Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_maskOf (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf; rw [fold_bit]; simp


theorem main :
  ∀ (N w : ℕ), PEqualNP.UniformTemplate.maskOf N (fun t => Nat.testBit w t) = w % 2 ^ N := by
  intro N w
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, Nat.testBit_mod_two_pow]

end PEqualNP.Outside.L_lib_24977_aux

theorem PEqualNP.Outside.L_lib_24977 :
  ∀ (N w : ℕ), PEqualNP.UniformTemplate.maskOf N (fun t => Nat.testBit w t) = w % 2 ^ N := by
  exact PEqualNP.Outside.L_lib_24977_aux.main

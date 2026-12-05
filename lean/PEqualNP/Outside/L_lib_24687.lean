import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24687_aux

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

end PEqualNP.Outside.L_lib_24687_aux

open PEqualNP.Outside.L_lib_24687_aux in
theorem PEqualNP.Outside.L_lib_24687 :
    (∀ (N : ℕ) (p q : ℕ → Bool),
  (PEqualNP.UniformTemplate.maskOf N p = PEqualNP.UniformTemplate.maskOf N q ↔ ∀ t : ℕ, t < N → p t = q t)) := by
  intro N p q
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simpa [testBit_maskOf, ht] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, testBit_maskOf]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]

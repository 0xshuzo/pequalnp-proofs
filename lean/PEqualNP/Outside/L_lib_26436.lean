import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26436_aux

def f : ℕ → ℕ
  | 1 => 0
  | 0 => 4
  | _ => 1

def g : ℕ → ℕ
  | 2 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 5
  | 5 => 6
  | _ => 7

def p : ℕ → ℕ
  | 0 => 1
  | n + 1 => f (p n)

def q : ℕ → ℕ
  | 0 => 2
  | n + 1 => g (q n)

theorem hp : ∀ n, p n = 0 ∨ p n = 1 ∨ p n = 4 := by
  intro n
  induction n with
  | zero => simp [p]
  | succ n ih =>
    show f (p n) = 0 ∨ f (p n) = 1 ∨ f (p n) = 4
    rcases ih with h | h | h <;> rw [h] <;> decide

theorem hq : ∀ n, q n = 2 ∨ q n = 5 ∨ q n = 6 ∨ q n = 7 ∨ q n = 8 ∨ q n = 9 := by
  intro n
  induction n with
  | zero => simp [q]
  | succ n ih =>
    show g (q n) = 2 ∨ g (q n) = 5 ∨ g (q n) = 6 ∨ g (q n) = 7 ∨ g (q n) = 8 ∨ g (q n) = 9
    rcases ih with h | h | h | h | h | h <;> rw [h] <;> decide

end PEqualNP.Outside.L_lib_26436_aux

open PEqualNP.Outside.L_lib_26436_aux in
theorem PEqualNP.Outside.L_lib_26436 : let N : List (List ℕ) := [[2, 4, 5], [0, 5], [3, 7], [1, 4], [1, 9], [1, 6], [0, 7], [1, 8], [3, 9], [1, 5]]
∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro i
    show f (p i) ∈ N.getD (p i) [] ∧ g (q i) ∈ N.getD (q i) []
    constructor
    · rcases hp i with h | h | h <;> rw [h] <;> decide
    · rcases hq i with h | h | h | h | h | h <;> rw [h] <;> decide
  · intro i j
    rcases hp i with h | h | h <;> rcases hq j with h' | h' | h' | h' | h' | h' <;>
      rw [h, h'] <;> decide

import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28368_aux

def N : List (List ℕ) := [[2], [5], [10, 11], [12, 13], [0], [10], [11], [12], [13], [1], [3, 6], [3, 7], [4, 8], [4, 9]]
def wp : List ℕ := [0, 2, 11, 7, 12, 4]
def wq : List ℕ := [1, 5, 10, 3, 13, 9]

def ix : ℕ → ℕ
  | 0 => 0
  | i + 1 => if ix i + 1 < 6 then ix i + 1 else 0

theorem ix_lt : ∀ i, ix i < 6 := by
  intro i
  induction i with
  | zero => decide
  | succ i ih => simp only [ix]; split_ifs <;> omega

theorem stepP : ∀ k, k < 6 → wp.getD (if k + 1 < 6 then k + 1 else 0) 0 ∈ N.getD (wp.getD k 0) [] := by
  decide

theorem stepQ : ∀ k, k < 6 → wq.getD (if k + 1 < 6 then k + 1 else 0) 0 ∈ N.getD (wq.getD k 0) [] := by
  decide

theorem apart : ∀ k, k < 6 → ∀ l, l < 6 → wp.getD k 0 ≠ wq.getD l 0 := by
  decide

end PEqualNP.Outside.L_lib_28368_aux

open PEqualNP.Outside.L_lib_28368_aux in
theorem PEqualNP.Outside.L_lib_28368 :
    let N : List (List ℕ) := [[2], [5], [10, 11], [12, 13], [0], [10], [11], [12], [13], [1], [3, 6], [3, 7], [4, 8], [4, 9]]
    (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  refine ⟨fun i => wp.getD (ix i) 0, fun i => wq.getD (ix i) 0, rfl, rfl, fun i => ⟨?_, ?_⟩,
    fun i j => apart _ (ix_lt i) _ (ix_lt j)⟩
  · exact stepP (ix i) (ix_lt i)
  · exact stepQ (ix i) (ix_lt i)

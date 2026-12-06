import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26521_aux

def fP (i : ℕ) : ℕ := if i < 0 then i else 0 + (i - 0) % 5

theorem fP_lt (i : ℕ) : fP i < 5 := by
  unfold fP; split_ifs <;> omega

theorem fP_succ (i : ℕ) : fP (i + 1) = if fP i + 1 < 5 then fP i + 1 else 0 := by
  unfold fP; split_ifs <;> omega

def fQ (i : ℕ) : ℕ := if i < 0 then i else 0 + (i - 0) % 5

theorem fQ_lt (i : ℕ) : fQ i < 5 := by
  unfold fQ; split_ifs <;> omega

theorem fQ_succ (i : ℕ) : fQ (i + 1) = if fQ i + 1 < 5 then fQ i + 1 else 0 := by
  unfold fQ; split_ifs <;> omega

end PEqualNP.Outside.L_lib_26521_aux

open PEqualNP.Outside.L_lib_26521_aux in
theorem PEqualNP.Outside.L_lib_26521 :
    let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [0, 9], [1, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => ([0, 2, 4, 6, 8] : List ℕ).getD (fP i) 0, fun i => ([1, 3, 5, 7, 9] : List ℕ).getD (fQ i) 0,
    by simp [fP], by simp [fQ], ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show ([0, 2, 4, 6, 8] : List ℕ).getD (fP (i + 1)) 0 ∈ N.getD (([0, 2, 4, 6, 8] : List ℕ).getD (fP i) 0) []
      rw [fP_succ i]
      have hk := fP_lt i
      generalize fP i = k at hk ⊢
      revert k; decide
    · show ([1, 3, 5, 7, 9] : List ℕ).getD (fQ (i + 1)) 0 ∈ N.getD (([1, 3, 5, 7, 9] : List ℕ).getD (fQ i) 0) []
      rw [fQ_succ i]
      have hk := fQ_lt i
      generalize fQ i = k at hk ⊢
      revert k; decide
  · intro i j
    show ([0, 2, 4, 6, 8] : List ℕ).getD (fP i) 0 ≠ ([1, 3, 5, 7, 9] : List ℕ).getD (fQ j) 0
    have hk := fP_lt i
    have hl := fQ_lt j
    generalize fP i = k at hk ⊢
    generalize fQ j = l at hl ⊢
    revert k l; decide

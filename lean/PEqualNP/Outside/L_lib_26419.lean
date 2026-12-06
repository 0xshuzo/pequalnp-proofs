import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26419_aux

def fP (i : ℕ) : ℕ := if i < 1 then i else 1 + (i - 1) % 2

theorem fP_lt (i : ℕ) : fP i < 3 := by
  unfold fP; split_ifs <;> omega

theorem fP_succ (i : ℕ) : fP (i + 1) = if fP i + 1 < 3 then fP i + 1 else 1 := by
  unfold fP; split_ifs <;> omega

def fQ (i : ℕ) : ℕ := if i < 0 then i else 0 + (i - 0) % 4

theorem fQ_lt (i : ℕ) : fQ i < 4 := by
  unfold fQ; split_ifs <;> omega

theorem fQ_succ (i : ℕ) : fQ (i + 1) = if fQ i + 1 < 4 then fQ i + 1 else 0 := by
  unfold fQ; split_ifs <;> omega

end PEqualNP.Outside.L_lib_26419_aux

open PEqualNP.Outside.L_lib_26419_aux in
theorem PEqualNP.Outside.L_lib_26419 :
    let N : List (List ℕ) := [[1, 3], [2, 4, 6], [3, 5], [4, 6], [5, 7], [0, 6], [1, 7], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  refine ⟨fun i => ([0, 1, 6] : List ℕ).getD (fP i) 0, fun i => ([4, 7, 2, 3] : List ℕ).getD (fQ i) 0,
    by simp [fP], by simp [fQ], ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · show ([0, 1, 6] : List ℕ).getD (fP (i + 1)) 0 ∈ N.getD (([0, 1, 6] : List ℕ).getD (fP i) 0) []
      rw [fP_succ i]
      have hk := fP_lt i
      generalize fP i = k at hk ⊢
      revert k; decide
    · show ([4, 7, 2, 3] : List ℕ).getD (fQ (i + 1)) 0 ∈ N.getD (([4, 7, 2, 3] : List ℕ).getD (fQ i) 0) []
      rw [fQ_succ i]
      have hk := fQ_lt i
      generalize fQ i = k at hk ⊢
      revert k; decide
  · intro i j
    show ([0, 1, 6] : List ℕ).getD (fP i) 0 ≠ ([4, 7, 2, 3] : List ℕ).getD (fQ j) 0
    have hk := fP_lt i
    have hl := fQ_lt j
    generalize fP i = k at hk ⊢
    generalize fQ j = l at hl ⊢
    revert k l; decide

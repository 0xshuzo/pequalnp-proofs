import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26496

theorem walk (f : ℕ → ℕ) (S : List ℕ) (s : ℕ) (hs : s ∈ S)
    (hc : ∀ v ∈ S, f v ∈ S) : ∀ i, f^[i] s ∈ S := by
  intro i
  induction i with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hc _ ih

end PEqualNP.Outside.L_lib_26496

theorem PEqualNP.Outside.L_lib_26496 : (let N : List (List ℕ) := [[2, 5], [4, 5], [1, 3, 5], [1, 4, 5], [0, 5], [0, 1, 2, 3, 4]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  have hA : ∀ v ∈ ([0, 2, 3, 4] : List ℕ), ([2, 0, 3, 4, 0, 0] : List ℕ).getD v 0 ∈ ([0, 2, 3, 4] : List ℕ) := by decide
  have hB : ∀ v ∈ ([1, 5] : List ℕ), ([0, 5, 0, 0, 0, 1] : List ℕ).getD v 0 ∈ ([1, 5] : List ℕ) := by decide
  have sA : ∀ v ∈ ([0, 2, 3, 4] : List ℕ), ([2, 0, 3, 4, 0, 0] : List ℕ).getD v 0 ∈ N.getD v [] := by decide
  have sB : ∀ v ∈ ([1, 5] : List ℕ), ([0, 5, 0, 0, 0, 1] : List ℕ).getD v 0 ∈ N.getD v [] := by decide
  have dAB : ∀ v ∈ ([0, 2, 3, 4] : List ℕ), v ∉ ([1, 5] : List ℕ) := by decide
  have wA := PEqualNP.Outside.L_lib_26496.walk (fun v => ([2, 0, 3, 4, 0, 0] : List ℕ).getD v 0) _ 0 (by decide) hA
  have wB := PEqualNP.Outside.L_lib_26496.walk (fun v => ([0, 5, 0, 0, 0, 1] : List ℕ).getD v 0) _ 1 (by decide) hB
  refine ⟨fun i => (fun v => ([2, 0, 3, 4, 0, 0] : List ℕ).getD v 0)^[i] 0,
    fun i => (fun v => ([0, 5, 0, 0, 0, 1] : List ℕ).getD v 0)^[i] 1, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [Function.iterate_succ_apply']
    exact ⟨sA _ (wA i), sB _ (wB i)⟩
  · intro i j h
    apply dAB _ (wA i)
    beta_reduce at h
    rw [h]
    exact wB j

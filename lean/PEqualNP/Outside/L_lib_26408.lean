import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26408 : (
  let N : List (List ℕ) := [[1, 3], [2, 4], [0, 1, 3], [1, 2], [0, 2]]
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
  ) := by
  dsimp only
  let N : List (List ℕ) := [[1, 3], [2, 4], [0, 1, 3], [1, 2], [0, 2]]
  let P : List ℕ := [3, 2]
  let Q : List ℕ := [4, 0, 1]
  refine ⟨fun i => P.getD (i % 2) 0, fun i => Q.getD (i % 3) 0, rfl, rfl, ?_, ?_⟩
  · have hp : ∀ r : Fin 2, P.getD ((r.val + 1) % 2) 0 ∈ N.getD (P.getD r.val 0) [] := by decide
    have hq : ∀ r : Fin 3, Q.getD ((r.val + 1) % 3) 0 ∈ N.getD (Q.getD r.val 0) [] := by decide
    intro i
    dsimp only
    have h1 : (i + 1) % 2 = (i % 2 + 1) % 2 := by omega
    have h2 : (i + 1) % 3 = (i % 3 + 1) % 3 := by omega
    rw [h1, h2]
    exact ⟨hp ⟨i % 2, Nat.mod_lt _ (by decide)⟩, hq ⟨i % 3, Nat.mod_lt _ (by decide)⟩⟩
  · have hdisj : ∀ (r : Fin 2) (s : Fin 3), P.getD r.val 0 ≠ Q.getD s.val 0 := by decide
    intro i j
    dsimp only
    exact hdisj ⟨i % 2, Nat.mod_lt _ (by decide)⟩ ⟨j % 3, Nat.mod_lt _ (by decide)⟩

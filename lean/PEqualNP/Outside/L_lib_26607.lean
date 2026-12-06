import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26607_aux

theorem key : ∀ a0 ∈ [0], ∀ a1 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD a0 [],
    ∀ a2 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD a1 [],
    ∀ a3 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD a2 [],
    ∀ a4 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD a3 [],
    ∀ b0 ∈ [2], ∀ b1 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD b0 [],
    ∀ b2 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD b1 [],
    ∀ b3 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD b2 [],
    ∀ b4 ∈ ([[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]] : List (List ℕ)).getD b3 [],
    ¬ (∀ x ∈ [a0, a1, a2, a3, a4], ∀ y ∈ [b0, b1, b2, b3, b4], x ≠ y) := by
  decide

end PEqualNP.Outside.L_lib_26607_aux

theorem PEqualNP.Outside.L_lib_26607 : (let N : List (List ℕ) := [[1, 5], [3, 5], [1, 3, 4], [4, 6], [0, 7], [2, 6], [2, 7], [0, 2, 5, 6]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  refine PEqualNP.Outside.L_lib_26607_aux.key (p 0) (by simp [hp0]) (p 1) (hstep 0).1 (p 2) (hstep 1).1
    (p 3) (hstep 2).1 (p 4) (hstep 3).1 (q 0) (by simp [hq0]) (q 1) (hstep 0).2 (q 2) (hstep 1).2
    (q 3) (hstep 2).2 (q 4) (hstep 3).2 ?_
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact hdisj _ _

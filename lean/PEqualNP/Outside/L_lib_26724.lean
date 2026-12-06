import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26724 :
    let N : List (List ℕ) := [[1, 2, 3], [0, 2, 5], [0, 1], [1, 4], [1, 2], [2, 6], [0, 2]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hs, hdisj⟩
  have key : ∀ a0 ∈ [3], ∀ a1 ∈ N.getD a0 [], ∀ a2 ∈ N.getD a1 [], ∀ a3 ∈ N.getD a2 [], ∀ b0 ∈ [5], ∀ b1 ∈ N.getD b0 [], ∀ b2 ∈ N.getD b1 [], ∀ b3 ∈ N.getD b2 [], ([a0, a1, a2, a3].any (fun x => decide (x ∈ [b0, b1, b2, b3]))) = true := by decide +kernel
  have F := key (p 0) (by simp [hp0]) (p 1) (hs 0).1 (p 2) (hs 1).1 (p 3) (hs 2).1 (q 0) (by simp [hq0]) (q 1) (hs 0).2 (q 2) (hs 1).2 (q 3) (hs 2).2
  simp [hdisj] at F

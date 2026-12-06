import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26668

def Nl : List (List ℕ) := [[1, 4], [2, 4, 6], [3, 6], [0, 6, 7], [5, 6], [1, 2, 3], [3, 5, 7], [0, 1, 2, 5]]

theorem key : ∀ a1 ∈ Nl.getD 0 [], ∀ a2 ∈ Nl.getD a1 [], ∀ a3 ∈ Nl.getD a2 [], ∀ a4 ∈ Nl.getD a3 [], ∀ b1 ∈ Nl.getD 5 [], ∀ b2 ∈ Nl.getD b1 [], ∀ b3 ∈ Nl.getD b2 [], ∀ b4 ∈ Nl.getD b3 [],
    ∃ i : Fin 5, ∃ j : Fin 5, [0, a1, a2, a3, a4].getD i 0 = [5, b1, b2, b3, b4].getD j 0 := by
  decide +kernel

end PEqualNP.Outside.L_lib_26668

theorem PEqualNP.Outside.L_lib_26668 : let N : List (List ℕ) := [[1, 4], [2, 4, 6], [3, 6], [0, 6, 7], [5, 6], [1, 2, 3], [3, 5, 7], [0, 1, 2, 5]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  rintro ⟨p, q, hp, hq, hs, hd⟩
  have h1 : p 1 ∈ PEqualNP.Outside.L_lib_26668.Nl.getD 0 [] := by
    have h := (hs 0).1; rw [hp] at h; exact h
  have g1 : q 1 ∈ PEqualNP.Outside.L_lib_26668.Nl.getD 5 [] := by
    have h := (hs 0).2; rw [hq] at h; exact h
  obtain ⟨i, j, hij⟩ := PEqualNP.Outside.L_lib_26668.key (p 1) h1 (p 2) (hs 1).1 (p 3) (hs 2).1 (p 4) (hs 3).1 (q 1) g1 (q 2) (hs 1).2 (q 3) (hs 2).2 (q 4) (hs 3).2
  have hA : ∀ i : Fin 5, [0, p 1, p 2, p 3, p 4].getD i 0 = p i := by
    intro i; fin_cases i <;> simp [hp]
  have hB : ∀ j : Fin 5, [5, q 1, q 2, q 3, q 4].getD j 0 = q j := by
    intro j; fin_cases j <;> simp [hq]
  exact hd i j (by rw [← hA i, ← hB j]; exact hij)

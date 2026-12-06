import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26241

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
set_option maxRecDepth 100000 in
theorem key : ∀ a0 : Fin 3, a0 = 0 → ∀ a1 : Fin 3, a1 = 1 → ∀ a2 a3 a4 a5 a6 a7 a8 a9 : Fin 3, a0 = a1 ∨ a0 = a4 ∨ a0 = a8 ∨ a1 = a2 ∨ a1 = a7 ∨ a2 = a3 ∨ a2 = a5 ∨ a2 = a6 ∨ a2 = a7 ∨ a2 = a8 ∨ a2 = a9 ∨ a3 = a4 ∨ a3 = a9 ∨ a4 = a9 ∨ a5 = a6 ∨ a5 = a9 ∨ a6 = a7 ∨ a8 = a9 := by decide +kernel

theorem relabel : ∀ p q c d : Fin 3, p ≠ q → (if c = p then 0 else if c = q then 1 else 2 : Fin 3) = (if d = p then 0 else if d = q then 1 else 2) → c = d := by decide

end PEqualNP.Outside.L_lib_26241

theorem PEqualNP.Outside.L_lib_26241 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 1), (0, 4), (0, 8), (1, 2), (1, 7), (2, 3), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 4), (3, 9), (4, 9), (5, 6), (5, 9), (6, 7), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h01 : col 0 ≠ col 1 := h (0, 1) (by simp)
  have inj : ∀ c d : Fin 3, (fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) c = (fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) d → c = d := fun c d e => PEqualNP.Outside.L_lib_26241.relabel _ _ c d h01 e
  rcases PEqualNP.Outside.L_lib_26241.key ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 0)) (by simp) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 1)) (by simp [Ne.symm h01]) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 2)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 3)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 4)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 5)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 6)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 7)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 8)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 1 then 1 else 2 : Fin 3)) (col 9)) with k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8 | k9 | k10 | k11 | k12 | k13 | k14 | k15 | k16 | k17
  · exact h (0, 1) (by simp) (inj _ _ k0)
  · exact h (0, 4) (by simp) (inj _ _ k1)
  · exact h (0, 8) (by simp) (inj _ _ k2)
  · exact h (1, 2) (by simp) (inj _ _ k3)
  · exact h (1, 7) (by simp) (inj _ _ k4)
  · exact h (2, 3) (by simp) (inj _ _ k5)
  · exact h (2, 5) (by simp) (inj _ _ k6)
  · exact h (2, 6) (by simp) (inj _ _ k7)
  · exact h (2, 7) (by simp) (inj _ _ k8)
  · exact h (2, 8) (by simp) (inj _ _ k9)
  · exact h (2, 9) (by simp) (inj _ _ k10)
  · exact h (3, 4) (by simp) (inj _ _ k11)
  · exact h (3, 9) (by simp) (inj _ _ k12)
  · exact h (4, 9) (by simp) (inj _ _ k13)
  · exact h (5, 6) (by simp) (inj _ _ k14)
  · exact h (5, 9) (by simp) (inj _ _ k15)
  · exact h (6, 7) (by simp) (inj _ _ k16)
  · exact h (8, 9) (by simp) (inj _ _ k17)

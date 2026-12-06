import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26250

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
set_option maxRecDepth 100000 in
theorem key : ∀ a0 : Fin 3, a0 = 0 → ∀ a5 : Fin 3, a5 = 1 → ∀ a1 a2 a3 a4 a6 a7 a8 a9 : Fin 3, a0 = a5 ∨ a0 = a8 ∨ a0 = a9 ∨ a1 = a6 ∨ a1 = a7 ∨ a1 = a8 ∨ a2 = a3 ∨ a2 = a4 ∨ a2 = a6 ∨ a2 = a8 ∨ a3 = a4 ∨ a3 = a5 ∨ a3 = a7 ∨ a4 = a5 ∨ a4 = a7 ∨ a5 = a9 ∨ a6 = a9 := by decide +kernel

theorem relabel : ∀ p q c d : Fin 3, p ≠ q → (if c = p then 0 else if c = q then 1 else 2 : Fin 3) = (if d = p then 0 else if d = q then 1 else 2) → c = d := by decide

end PEqualNP.Outside.L_lib_26250

theorem PEqualNP.Outside.L_lib_26250 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 7), (4, 5), (4, 7), (5, 9), (6, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, h⟩
  subst hE
  have h01 : col 0 ≠ col 5 := h (0, 5) (by simp)
  have inj : ∀ c d : Fin 3, (fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) c = (fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) d → c = d := fun c d e => PEqualNP.Outside.L_lib_26250.relabel _ _ c d h01 e
  rcases PEqualNP.Outside.L_lib_26250.key ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 0)) (by simp) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 5)) (by simp [Ne.symm h01]) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 1)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 2)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 3)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 4)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 6)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 7)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 8)) ((fun c : Fin 3 => (if c = col 0 then 0 else if c = col 5 then 1 else 2 : Fin 3)) (col 9)) with k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8 | k9 | k10 | k11 | k12 | k13 | k14 | k15 | k16
  · exact h (0, 5) (by simp) (inj _ _ k0)
  · exact h (0, 8) (by simp) (inj _ _ k1)
  · exact h (0, 9) (by simp) (inj _ _ k2)
  · exact h (1, 6) (by simp) (inj _ _ k3)
  · exact h (1, 7) (by simp) (inj _ _ k4)
  · exact h (1, 8) (by simp) (inj _ _ k5)
  · exact h (2, 3) (by simp) (inj _ _ k6)
  · exact h (2, 4) (by simp) (inj _ _ k7)
  · exact h (2, 6) (by simp) (inj _ _ k8)
  · exact h (2, 8) (by simp) (inj _ _ k9)
  · exact h (3, 4) (by simp) (inj _ _ k10)
  · exact h (3, 5) (by simp) (inj _ _ k11)
  · exact h (3, 7) (by simp) (inj _ _ k12)
  · exact h (4, 5) (by simp) (inj _ _ k13)
  · exact h (4, 7) (by simp) (inj _ _ k14)
  · exact h (5, 9) (by simp) (inj _ _ k15)
  · exact h (6, 9) (by simp) (inj _ _ k16)

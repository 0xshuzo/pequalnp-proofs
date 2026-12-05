import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25354 : ∀ (n : ℕ) (c : ZMod n) (f1 f2 f3 f4 h : ZMod n → ZMod n),
  (∀ a b : ZMod n, f1 a + f2 b + h (a + b) = 0) → (∀ a b : ZMod n, f3 a + f4 b + h (a + b + c) = 0) →
  ∃ s : ZMod n, (∀ a : ZMod n, f1 a = f1 0 + s * a) ∧ (∀ a : ZMod n, f2 a = f2 0 + s * a) ∧ (∀ a : ZMod n, f3 a = f3 0 + s * a) ∧ (∀ a : ZMod n, f4 a = f4 0 + s * a) ∧ f1 0 + f2 0 - f3 0 - f4 0 = -(s * c) := by
  intro n c f1 f2 f3 f4 h H1 H2
  have hadd : ∀ a b : ZMod n, h (a + b) + f1 0 + f2 0
      = (h a + f1 0 + f2 0) + (h b + f1 0 + f2 0) := by
    intro a b
    have e1 := H1 a b
    have e2 := H1 a 0
    have e3 := H1 0 b
    rw [add_zero] at e2
    rw [zero_add] at e3
    linear_combination e1 - e2 - e3
  have hlin : ∀ x : ZMod n, h x + f1 0 + f2 0 = x * (h 1 + f1 0 + f2 0) := by
    let G : ZMod n →+ ZMod n :=
      AddMonoidHom.mk' (fun x => h x + f1 0 + f2 0) hadd
    intro x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    have key : G ((k : ZMod n)) = G (k • (1 : ZMod n)) := by
      rw [zsmul_eq_mul, mul_one]
    rw [map_zsmul, zsmul_eq_mul] at key
    simpa [G] using key
  refine ⟨-(h 1 + f1 0 + f2 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have e2 := H1 a 0
    rw [add_zero] at e2
    linear_combination e2 - hlin a
  · intro b
    have e3 := H1 0 b
    have e4 := H1 0 0
    rw [zero_add] at e3
    rw [add_zero] at e4
    linear_combination e3 - e4 - hlin b + hlin 0
  · intro a
    have e3 := H2 a 0
    have e4 := H2 0 0
    simp only [add_zero, zero_add] at e3 e4
    linear_combination e3 - e4 - hlin (a + c) + hlin c
  · intro b
    have e3 := H2 0 b
    have e4 := H2 0 0
    simp only [add_zero, zero_add] at e3 e4
    linear_combination e3 - e4 - hlin (b + c) + hlin c
  · have e4 := H2 0 0
    simp only [add_zero, zero_add] at e4
    linear_combination hlin c - e4

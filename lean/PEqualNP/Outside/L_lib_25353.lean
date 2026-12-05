import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25353 : ∀ (n : ℕ) (f g h : ZMod n → ZMod n), (∀ a b : ZMod n, f a + g b + h (a + b) = 0) →
  ∃ s : ZMod n, (∀ a : ZMod n, f a = f 0 + s * a) ∧ (∀ a : ZMod n, g a = g 0 + s * a) ∧ (∀ a : ZMod n, h a = -(f 0) - g 0 - s * a) := by
  intro n f g h H
  have hf : ∀ a, f a = -(h a) - g 0 := fun a => by
    have := H a 0; rw [add_zero] at this; linear_combination this
  have hg : ∀ b, g b = -(h b) - f 0 := fun b => by
    have := H 0 b; rw [zero_add] at this; linear_combination this
  have h00 : f 0 + g 0 + h 0 = 0 := by simpa using H 0 0
  have hadd : ∀ a b, h (a + b) - h 0 = (h a - h 0) + (h b - h 0) := fun a b => by
    have := H a b; rw [hf a, hg b] at this; linear_combination this + h00
  let K : ZMod n →+ ZMod n := AddMonoidHom.mk' (fun a => h a - h 0) hadd
  have hK : ∀ a, h a - h 0 = a * (h 1 - h 0) := fun a => by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    have e : K ((z : ZMod n)) = (z : ZMod n) * K 1 := by
      have := map_zsmul K z 1
      simpa only [zsmul_eq_mul, mul_one] using this
    simpa [K] using e
  refine ⟨h 0 - h 1, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [hf a, hf 0]; linear_combination (-1 : ZMod n) * hK a
  · rw [hg a, hg 0]; linear_combination (-1 : ZMod n) * hK a
  · linear_combination hK a + h00

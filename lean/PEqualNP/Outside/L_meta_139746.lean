import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139746 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871610005734490367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

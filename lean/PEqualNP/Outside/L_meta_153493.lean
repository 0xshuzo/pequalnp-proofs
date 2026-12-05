import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153493 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302426809957023744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

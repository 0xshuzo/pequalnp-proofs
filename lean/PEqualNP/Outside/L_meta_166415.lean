import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166415 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738250270442571912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

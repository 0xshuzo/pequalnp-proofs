import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152621 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102528146640655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

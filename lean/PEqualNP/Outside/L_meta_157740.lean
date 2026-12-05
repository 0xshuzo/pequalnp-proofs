import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157740 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216974381141392122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

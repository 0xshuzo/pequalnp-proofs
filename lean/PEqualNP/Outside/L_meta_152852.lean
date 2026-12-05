import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152852 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817236099705514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

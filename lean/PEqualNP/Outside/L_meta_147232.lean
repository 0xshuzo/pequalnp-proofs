import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67554685647626400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

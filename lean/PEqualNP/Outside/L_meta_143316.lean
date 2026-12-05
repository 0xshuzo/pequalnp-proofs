import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105860519009755136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

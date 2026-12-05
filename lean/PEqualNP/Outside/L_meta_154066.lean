import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154066 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18364833605632196316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

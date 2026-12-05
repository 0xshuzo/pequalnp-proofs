import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408313356889323383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

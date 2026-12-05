import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155283 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043140631261376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166679 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71793707019341823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

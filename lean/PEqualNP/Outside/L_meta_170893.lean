import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170893 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187651412787182 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

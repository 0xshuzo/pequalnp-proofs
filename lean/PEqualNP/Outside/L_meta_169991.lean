import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169991 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68466831615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

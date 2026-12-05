import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2004331178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

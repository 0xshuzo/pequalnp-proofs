import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152958 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320347723638802632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

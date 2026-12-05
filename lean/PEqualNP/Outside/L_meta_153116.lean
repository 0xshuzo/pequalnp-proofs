import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153116 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (270432615792640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

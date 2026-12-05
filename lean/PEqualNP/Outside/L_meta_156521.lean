import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156521 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082850758397202183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

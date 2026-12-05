import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147014 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102579686248207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

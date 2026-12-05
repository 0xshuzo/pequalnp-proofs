import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170083281239978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

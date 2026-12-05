import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142761 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658016762494960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 2]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

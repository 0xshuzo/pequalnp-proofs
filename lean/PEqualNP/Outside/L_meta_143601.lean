import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185971830783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

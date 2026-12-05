import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5623392890891423242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

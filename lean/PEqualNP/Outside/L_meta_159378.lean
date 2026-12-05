import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159378 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18032688064974879296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

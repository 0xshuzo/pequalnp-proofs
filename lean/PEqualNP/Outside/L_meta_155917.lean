import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155917 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926087670988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

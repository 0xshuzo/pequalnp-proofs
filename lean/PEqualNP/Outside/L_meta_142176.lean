import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441865175543753386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

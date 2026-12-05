import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153938 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297899751217212074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142599 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487545339084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

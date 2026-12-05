import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169103 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226067695403532288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

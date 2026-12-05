import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155921 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57420895262343180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

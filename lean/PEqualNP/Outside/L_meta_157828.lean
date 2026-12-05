import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297360174475706348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

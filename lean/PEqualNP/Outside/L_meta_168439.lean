import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168439 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144141700092176384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

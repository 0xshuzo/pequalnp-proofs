import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168385 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073642491904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

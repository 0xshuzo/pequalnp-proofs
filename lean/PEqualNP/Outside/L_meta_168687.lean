import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168687 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1121131389598502671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

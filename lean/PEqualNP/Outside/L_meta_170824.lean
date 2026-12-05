import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170824 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859419090688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

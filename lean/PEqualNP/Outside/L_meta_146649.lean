import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146649 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419910082811699360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [8, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

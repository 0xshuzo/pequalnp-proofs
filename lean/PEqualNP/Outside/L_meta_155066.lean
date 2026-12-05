import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155066 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859146522368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

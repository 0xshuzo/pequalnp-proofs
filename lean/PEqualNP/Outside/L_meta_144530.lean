import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144530 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107157831286528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152858 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068828376989696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

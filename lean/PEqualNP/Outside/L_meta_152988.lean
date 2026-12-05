import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152988 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738098327639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

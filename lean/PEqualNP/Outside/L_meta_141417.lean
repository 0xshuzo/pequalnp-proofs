import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027756031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

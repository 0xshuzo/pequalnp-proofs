import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143866 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302063727494421981 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

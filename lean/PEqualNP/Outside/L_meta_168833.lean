import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446686976414305297 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

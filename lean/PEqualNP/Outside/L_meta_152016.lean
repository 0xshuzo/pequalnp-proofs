import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152016 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379188984066408192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

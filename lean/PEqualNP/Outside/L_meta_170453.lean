import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141094582300487680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

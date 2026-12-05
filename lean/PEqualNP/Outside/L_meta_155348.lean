import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155348 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441864445399312896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

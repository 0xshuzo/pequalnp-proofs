import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166871 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297658292450799535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

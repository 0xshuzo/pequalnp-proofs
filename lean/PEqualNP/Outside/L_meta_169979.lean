import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169979 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927623620107173888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

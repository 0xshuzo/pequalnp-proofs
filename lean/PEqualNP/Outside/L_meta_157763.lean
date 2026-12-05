import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157763 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844472174968843 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

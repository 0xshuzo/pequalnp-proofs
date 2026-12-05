import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157243 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361647000171378679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

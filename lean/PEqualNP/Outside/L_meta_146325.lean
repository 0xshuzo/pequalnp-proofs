import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530225104366250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

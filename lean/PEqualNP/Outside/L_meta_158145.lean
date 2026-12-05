import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158145 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574436481850146816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168382 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082422213836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

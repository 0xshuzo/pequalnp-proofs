import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170994 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170079238917903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

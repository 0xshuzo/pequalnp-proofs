import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170410 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392488947298074624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147244 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641733920216405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

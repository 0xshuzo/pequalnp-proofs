import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152934 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379190079030558720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

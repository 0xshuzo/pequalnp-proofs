import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153568 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441941333903863790 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

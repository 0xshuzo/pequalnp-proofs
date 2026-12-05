import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149102 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072294695683 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

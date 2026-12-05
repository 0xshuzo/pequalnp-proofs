import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149136 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (845520150135039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

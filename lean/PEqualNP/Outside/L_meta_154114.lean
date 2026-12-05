import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154114 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293878863239066419 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

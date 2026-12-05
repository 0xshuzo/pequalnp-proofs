import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165323 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726157136603422720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

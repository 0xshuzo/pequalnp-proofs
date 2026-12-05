import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152838 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

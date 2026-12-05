import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394382794312768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 1]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155440 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889382660301717488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

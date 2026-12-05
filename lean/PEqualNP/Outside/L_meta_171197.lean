import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197820544983695359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [3, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

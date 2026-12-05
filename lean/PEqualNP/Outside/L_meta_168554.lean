import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168554 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601168184902328490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 9]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

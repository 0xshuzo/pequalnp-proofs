import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156341 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144141701568528383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 8]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

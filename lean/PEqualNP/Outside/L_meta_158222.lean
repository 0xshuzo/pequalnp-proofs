import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158222 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423099810588131242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153141 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5514738009348 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

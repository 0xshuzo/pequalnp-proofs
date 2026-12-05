import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153058 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345506758033408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 7]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

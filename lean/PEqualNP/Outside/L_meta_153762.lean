import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153762 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814750823355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

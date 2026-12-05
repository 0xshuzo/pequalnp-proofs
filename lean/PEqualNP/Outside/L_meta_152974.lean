import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152974 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069682954495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 5]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

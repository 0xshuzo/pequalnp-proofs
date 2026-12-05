import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152540 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (134219776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 1]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

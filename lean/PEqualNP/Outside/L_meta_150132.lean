import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150132 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446613229829327103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [5, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [9, 8]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

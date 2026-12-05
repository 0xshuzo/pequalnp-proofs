import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072652521727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [2, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 7]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

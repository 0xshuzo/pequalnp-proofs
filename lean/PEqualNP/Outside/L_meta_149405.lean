import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149405 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926089912319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [1, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 9]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

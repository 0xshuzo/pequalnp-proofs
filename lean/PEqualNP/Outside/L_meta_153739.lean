import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153739 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073625336320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 5]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

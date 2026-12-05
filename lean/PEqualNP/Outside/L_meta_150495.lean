import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150495 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709529615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

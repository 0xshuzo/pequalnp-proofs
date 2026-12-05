import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923207459700735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

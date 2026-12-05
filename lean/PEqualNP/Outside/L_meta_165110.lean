import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165110 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5348107222990655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

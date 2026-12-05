import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168228 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445843354643070975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [3, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

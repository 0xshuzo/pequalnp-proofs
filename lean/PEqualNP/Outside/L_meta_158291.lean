import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158291 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12303740447183842047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 0]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

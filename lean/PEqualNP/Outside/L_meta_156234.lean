import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156234 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305596714582478847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

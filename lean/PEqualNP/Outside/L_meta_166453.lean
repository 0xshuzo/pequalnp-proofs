import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641732505272575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

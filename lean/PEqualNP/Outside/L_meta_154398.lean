import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154398 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14743039816108723353 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [3, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

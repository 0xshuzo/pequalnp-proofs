import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360568349932977920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

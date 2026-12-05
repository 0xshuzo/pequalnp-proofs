import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155419 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725161525750272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

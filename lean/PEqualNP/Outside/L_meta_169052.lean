import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169052 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18360327733986197504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 5]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

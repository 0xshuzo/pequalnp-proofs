import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646760653471577856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

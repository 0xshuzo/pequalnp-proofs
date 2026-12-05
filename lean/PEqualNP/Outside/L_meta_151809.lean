import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (252684970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 9]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

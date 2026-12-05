import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723402780663810815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

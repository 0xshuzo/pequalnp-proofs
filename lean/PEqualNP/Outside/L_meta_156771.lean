import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156771 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721382704611328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

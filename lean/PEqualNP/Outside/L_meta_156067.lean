import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156067 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776120504014080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [4, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (88343876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [5, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

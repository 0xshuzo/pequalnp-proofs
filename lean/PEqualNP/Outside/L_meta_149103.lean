import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149103 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700030654419055615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

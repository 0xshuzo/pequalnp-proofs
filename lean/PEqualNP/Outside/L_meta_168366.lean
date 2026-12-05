import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168366 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361654722791001340 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156182 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339122452204093440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

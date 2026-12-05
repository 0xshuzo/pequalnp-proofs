import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166025 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250147921920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

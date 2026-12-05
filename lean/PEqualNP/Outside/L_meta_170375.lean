import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170375 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744052234715136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 5]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

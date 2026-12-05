import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164807 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750698655617023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298111961256405931 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [3, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

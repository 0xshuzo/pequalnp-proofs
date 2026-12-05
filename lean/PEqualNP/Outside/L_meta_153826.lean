import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153826 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316419617292159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

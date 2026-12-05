import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148299 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565876460920864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

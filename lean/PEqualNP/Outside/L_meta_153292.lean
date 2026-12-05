import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153292 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66992066674950314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 8]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

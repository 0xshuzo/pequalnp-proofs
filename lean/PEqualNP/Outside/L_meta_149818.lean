import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149818 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8301105202987234099 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 8]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

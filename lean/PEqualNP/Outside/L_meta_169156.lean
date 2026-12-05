import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169156 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216922729864626176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149447 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790989383761920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 3]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151366 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17356872963887988736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 2]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152931 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13194139533312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 1]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

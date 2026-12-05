import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446722809326464168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [0, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 4]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

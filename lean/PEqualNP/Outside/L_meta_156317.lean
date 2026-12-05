import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592318525520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [0, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

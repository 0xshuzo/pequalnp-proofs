import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157692 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463333172183050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 4]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

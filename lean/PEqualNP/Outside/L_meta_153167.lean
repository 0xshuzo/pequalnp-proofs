import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743867551109071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

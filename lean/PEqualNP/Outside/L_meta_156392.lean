import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156392 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868068828390359040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

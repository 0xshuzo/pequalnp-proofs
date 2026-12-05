import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157676 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226291996584050688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [10, 9]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

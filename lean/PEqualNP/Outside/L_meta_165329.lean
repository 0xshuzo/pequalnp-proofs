import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165329 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518691005661184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 4]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

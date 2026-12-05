import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709542741 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 7]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

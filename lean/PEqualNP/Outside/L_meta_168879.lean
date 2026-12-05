import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168879 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14753792383560646656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 4]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

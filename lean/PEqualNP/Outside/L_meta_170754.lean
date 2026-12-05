import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170754 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978709506026844979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

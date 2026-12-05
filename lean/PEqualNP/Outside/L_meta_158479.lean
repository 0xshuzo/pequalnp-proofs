import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472275312972136448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 2]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

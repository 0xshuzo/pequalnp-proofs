import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168372 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531906049315840546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

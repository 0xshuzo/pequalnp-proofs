import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154540 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578662051192242175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [10, 9]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

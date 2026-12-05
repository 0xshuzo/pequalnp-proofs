import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158650 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (511101108224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [5, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

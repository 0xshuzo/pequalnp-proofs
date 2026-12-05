import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157640 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1395855709123326975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [0, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

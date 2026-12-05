import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150431 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15335975354428052564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [11, 12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085040997695225856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [4, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 5]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

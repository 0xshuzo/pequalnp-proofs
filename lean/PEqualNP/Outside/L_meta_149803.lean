import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149803 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (196608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

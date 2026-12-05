import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18388461371784228912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 8]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

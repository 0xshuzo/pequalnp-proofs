import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149384 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080897995681046272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [4, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

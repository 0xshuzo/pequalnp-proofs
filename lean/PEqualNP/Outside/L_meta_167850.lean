import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744004990074831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 7]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

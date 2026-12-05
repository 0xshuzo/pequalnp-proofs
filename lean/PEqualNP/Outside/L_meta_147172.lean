import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147172 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069667290895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 5]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

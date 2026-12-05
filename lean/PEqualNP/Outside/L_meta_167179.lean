import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167179 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14376333579858739 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [2, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

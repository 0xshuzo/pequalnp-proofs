import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168627 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318012194012590080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

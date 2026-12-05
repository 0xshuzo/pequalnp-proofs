import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67835469134626815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

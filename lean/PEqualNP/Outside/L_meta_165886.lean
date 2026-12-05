import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165886 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038405103615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 2]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

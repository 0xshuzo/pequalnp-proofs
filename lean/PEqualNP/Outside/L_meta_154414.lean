import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154414 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727361991798988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165297 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328295958183936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 2]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

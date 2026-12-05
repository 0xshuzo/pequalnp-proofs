import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157337 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709486076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [1, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 5]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

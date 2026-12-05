import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167738 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350479635678625792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [5, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

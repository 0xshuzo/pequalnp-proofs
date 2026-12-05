import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150600 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400836037935359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 8]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

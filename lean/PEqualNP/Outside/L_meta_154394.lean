import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154394 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360293467814888448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

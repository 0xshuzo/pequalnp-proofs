import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155096 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814725063202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3972798441387603746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

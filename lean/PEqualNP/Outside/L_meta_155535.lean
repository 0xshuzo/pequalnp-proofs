import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978476166144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [1, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 7]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168131 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189126497279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [5, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

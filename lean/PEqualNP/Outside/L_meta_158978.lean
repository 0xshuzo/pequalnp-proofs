import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158978 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689330050028675618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

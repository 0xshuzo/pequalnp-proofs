import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168816 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340892350658600959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

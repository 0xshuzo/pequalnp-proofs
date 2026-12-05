import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166712 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1442799615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 5]⟩, ⟨.not, [12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

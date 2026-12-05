import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269950778086217475 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

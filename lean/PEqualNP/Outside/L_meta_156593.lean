import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156593 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382473050858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

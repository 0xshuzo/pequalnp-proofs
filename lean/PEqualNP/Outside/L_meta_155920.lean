import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155920 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736694005760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

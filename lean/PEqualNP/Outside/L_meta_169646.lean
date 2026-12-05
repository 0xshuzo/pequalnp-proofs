import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027799381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164772 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073418763776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

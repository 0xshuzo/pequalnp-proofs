import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148808 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829514670520340239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

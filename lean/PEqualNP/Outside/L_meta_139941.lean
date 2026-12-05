import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139941 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073706209024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

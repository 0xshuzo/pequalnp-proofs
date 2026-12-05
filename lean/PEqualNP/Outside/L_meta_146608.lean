import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146608 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709490963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

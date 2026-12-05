import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148897 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573992567406591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

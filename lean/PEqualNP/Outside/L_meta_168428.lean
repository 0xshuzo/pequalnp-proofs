import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168428 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427603478952739003 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

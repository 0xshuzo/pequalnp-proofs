import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155630 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085044313409978367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

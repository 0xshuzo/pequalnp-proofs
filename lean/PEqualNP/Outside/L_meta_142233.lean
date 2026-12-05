import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966923856183295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

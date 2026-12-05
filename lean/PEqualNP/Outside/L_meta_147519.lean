import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147519 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9404222469623687850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

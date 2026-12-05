import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139761 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259087065456768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

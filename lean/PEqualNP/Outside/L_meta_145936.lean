import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145936 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441940234376577024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143198 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297817657212313600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

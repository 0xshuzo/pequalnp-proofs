import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442518586014628080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954904823103616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

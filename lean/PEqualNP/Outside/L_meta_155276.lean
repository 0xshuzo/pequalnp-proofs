import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155276 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335611293450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

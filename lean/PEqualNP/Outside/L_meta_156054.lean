import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156054 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37529424243242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

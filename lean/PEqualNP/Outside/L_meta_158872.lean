import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158872 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446673430087467007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

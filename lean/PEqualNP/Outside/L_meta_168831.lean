import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168831 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838264609785022857 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

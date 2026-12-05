import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085100384957959437 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

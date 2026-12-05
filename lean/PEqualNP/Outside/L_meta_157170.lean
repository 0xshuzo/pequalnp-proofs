import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157170 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6913130914020089840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

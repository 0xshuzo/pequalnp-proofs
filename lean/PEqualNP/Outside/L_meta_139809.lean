import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382461893120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

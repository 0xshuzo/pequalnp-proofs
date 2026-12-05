import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170039 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382478539518 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791999077690026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165970 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357137812522066144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

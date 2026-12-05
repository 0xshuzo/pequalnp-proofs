import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164495 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870547208223387648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

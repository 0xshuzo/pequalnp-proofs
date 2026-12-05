import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153964 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518582128399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157840 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782938820018175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

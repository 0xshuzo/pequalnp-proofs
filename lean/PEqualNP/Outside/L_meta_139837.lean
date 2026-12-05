import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139837 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437172829282500352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

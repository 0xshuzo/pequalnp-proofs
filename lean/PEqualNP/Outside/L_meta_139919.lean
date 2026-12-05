import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139919 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757398570437955535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

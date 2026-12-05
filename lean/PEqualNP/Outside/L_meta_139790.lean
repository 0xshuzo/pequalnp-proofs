import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139790 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574984534393648896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

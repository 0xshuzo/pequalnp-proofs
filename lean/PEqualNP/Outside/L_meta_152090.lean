import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152090 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

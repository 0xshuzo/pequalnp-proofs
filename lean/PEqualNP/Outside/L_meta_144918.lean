import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144918 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073692839731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

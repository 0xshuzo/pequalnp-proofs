import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164954 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1224997794631843754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

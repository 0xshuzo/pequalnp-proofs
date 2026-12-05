import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168009 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095502991871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141899 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999652434928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146611 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602742530048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168992 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446690266359254016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

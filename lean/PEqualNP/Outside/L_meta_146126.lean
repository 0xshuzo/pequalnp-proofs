import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146126 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977061191680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

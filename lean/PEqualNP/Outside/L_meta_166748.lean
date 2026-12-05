import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166748 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602776146175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

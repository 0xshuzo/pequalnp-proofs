import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167142 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38113539828394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

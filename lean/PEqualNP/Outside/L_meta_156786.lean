import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850558190 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

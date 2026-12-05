import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156814 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230514997408877772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153347 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446478056320077583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

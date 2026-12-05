import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152329 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518896911450112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

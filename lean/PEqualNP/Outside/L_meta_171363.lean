import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209384423664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157447 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1357967600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

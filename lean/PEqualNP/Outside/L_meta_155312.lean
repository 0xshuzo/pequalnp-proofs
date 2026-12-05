import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155312 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699976786922491648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 3]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

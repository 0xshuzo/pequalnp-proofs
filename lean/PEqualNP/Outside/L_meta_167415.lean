import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167415 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5859520885686350643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

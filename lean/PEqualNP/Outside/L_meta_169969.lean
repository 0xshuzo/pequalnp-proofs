import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (584124465288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150608 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442769434705919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149912 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571339666837455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

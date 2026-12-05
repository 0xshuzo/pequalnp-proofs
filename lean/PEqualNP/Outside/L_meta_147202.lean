import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080863910821564175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

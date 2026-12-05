import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147010 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214277877823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [3]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

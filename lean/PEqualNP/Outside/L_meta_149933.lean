import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149933 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790990657843440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

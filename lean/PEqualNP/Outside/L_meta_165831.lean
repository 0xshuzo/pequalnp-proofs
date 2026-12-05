import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165831 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424226006847979439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

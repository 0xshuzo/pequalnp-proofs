import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165094 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2700083200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

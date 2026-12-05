import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150923 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278976512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

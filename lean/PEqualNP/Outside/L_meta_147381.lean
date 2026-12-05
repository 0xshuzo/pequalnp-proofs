import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914840128716799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

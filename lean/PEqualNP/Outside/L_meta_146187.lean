import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1077957973 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

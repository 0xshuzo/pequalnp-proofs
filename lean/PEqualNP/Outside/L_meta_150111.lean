import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150111 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (43656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

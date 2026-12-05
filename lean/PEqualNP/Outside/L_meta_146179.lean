import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146179 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17687312998722437119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

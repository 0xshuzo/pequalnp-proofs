import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146236 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (44975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.not, [5]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

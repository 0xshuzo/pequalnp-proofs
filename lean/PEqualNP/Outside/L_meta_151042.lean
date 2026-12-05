import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151042 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851479618997418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

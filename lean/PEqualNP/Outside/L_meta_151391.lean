import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (49258872543641600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151536 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519143629614945791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

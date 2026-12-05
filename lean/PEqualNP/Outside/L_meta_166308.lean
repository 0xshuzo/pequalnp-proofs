import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166308 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178197214092752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

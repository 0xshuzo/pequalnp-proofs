import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375530908880076800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

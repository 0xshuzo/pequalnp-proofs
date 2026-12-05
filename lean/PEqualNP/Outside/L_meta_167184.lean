import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216958927815503084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

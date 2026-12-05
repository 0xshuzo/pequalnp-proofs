import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166858 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659337080778719232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

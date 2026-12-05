import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640450346201088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

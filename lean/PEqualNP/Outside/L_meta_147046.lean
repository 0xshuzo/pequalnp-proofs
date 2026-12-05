import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216699451981103359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [13, 12]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

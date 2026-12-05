import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147171 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744022169944063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

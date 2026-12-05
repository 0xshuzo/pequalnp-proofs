import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145672 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069498819925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

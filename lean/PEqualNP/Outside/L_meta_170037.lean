import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658035003470643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

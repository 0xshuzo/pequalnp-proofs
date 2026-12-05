import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151442 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355442858939767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

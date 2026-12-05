import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151399 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214344934399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

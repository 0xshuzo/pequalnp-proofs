import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151784 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459565880202371618 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

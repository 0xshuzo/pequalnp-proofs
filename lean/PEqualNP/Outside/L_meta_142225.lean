import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142225 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641477108662464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

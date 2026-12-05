import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153351 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374911659652992204 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

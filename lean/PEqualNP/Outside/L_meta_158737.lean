import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158737 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586113880115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

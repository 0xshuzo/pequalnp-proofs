import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147475 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072301762111401196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

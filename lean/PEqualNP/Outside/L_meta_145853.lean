import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145853 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14770959040569474300 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

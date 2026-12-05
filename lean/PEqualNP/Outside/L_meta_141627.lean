import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141627 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920371754085846799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

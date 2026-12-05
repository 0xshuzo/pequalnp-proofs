import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168866 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (129738077140479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

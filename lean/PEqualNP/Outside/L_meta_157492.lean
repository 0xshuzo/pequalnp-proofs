import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157492 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349690628907690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

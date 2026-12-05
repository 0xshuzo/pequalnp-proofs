import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143312 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851467606458536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

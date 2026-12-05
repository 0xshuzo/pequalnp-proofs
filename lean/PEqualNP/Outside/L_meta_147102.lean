import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147102 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250072459981683440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

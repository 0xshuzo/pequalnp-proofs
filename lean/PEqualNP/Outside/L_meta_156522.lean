import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156522 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123139416814001 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

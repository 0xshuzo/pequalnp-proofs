import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157219 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342345312665600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

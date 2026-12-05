import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158326 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18383692716853690367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

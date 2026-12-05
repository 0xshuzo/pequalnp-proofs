import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155380 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321829888788004863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

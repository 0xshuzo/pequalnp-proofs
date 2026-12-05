import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160691 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913582881530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

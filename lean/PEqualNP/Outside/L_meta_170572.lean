import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170572 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814795009657002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

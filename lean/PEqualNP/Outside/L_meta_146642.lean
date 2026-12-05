import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470686265343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

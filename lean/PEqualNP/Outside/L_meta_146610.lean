import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146610 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894452224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

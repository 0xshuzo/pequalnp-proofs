import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313185112047808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

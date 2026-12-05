import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161736 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216198479033450496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

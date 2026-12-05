import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168998 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963560880076800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

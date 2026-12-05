import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169026 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779556084736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

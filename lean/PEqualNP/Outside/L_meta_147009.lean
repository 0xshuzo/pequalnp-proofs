import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147009 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445055228144189695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

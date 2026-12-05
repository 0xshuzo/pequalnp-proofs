import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829790622977622015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

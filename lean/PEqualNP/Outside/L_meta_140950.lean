import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140950 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196953082966835200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

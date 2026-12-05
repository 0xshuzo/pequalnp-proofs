import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141754 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038287258491813888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

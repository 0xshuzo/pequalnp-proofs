import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4128768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

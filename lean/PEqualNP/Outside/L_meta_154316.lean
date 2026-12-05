import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914687906679903316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

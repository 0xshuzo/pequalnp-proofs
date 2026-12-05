import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155346 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689345503322124288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

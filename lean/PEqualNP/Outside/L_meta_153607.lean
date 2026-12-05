import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153607 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474708336640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

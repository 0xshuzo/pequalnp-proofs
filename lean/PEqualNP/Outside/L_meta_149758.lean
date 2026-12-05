import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149758 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3727854588128919551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

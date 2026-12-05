import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153170 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75642964017152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

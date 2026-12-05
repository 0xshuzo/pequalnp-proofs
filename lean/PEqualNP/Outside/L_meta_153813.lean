import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153813 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298110880356237311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

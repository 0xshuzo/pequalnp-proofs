import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152477 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421771436916959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

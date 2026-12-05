import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157491 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6126114868866319364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

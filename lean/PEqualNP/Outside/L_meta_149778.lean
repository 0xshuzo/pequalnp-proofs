import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149778 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201950435770367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

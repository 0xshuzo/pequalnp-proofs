import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170877 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776947989905407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

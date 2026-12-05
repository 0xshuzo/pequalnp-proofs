import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154880 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715729117184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

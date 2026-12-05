import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158876 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (365072224597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

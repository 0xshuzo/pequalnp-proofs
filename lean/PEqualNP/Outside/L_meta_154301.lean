import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914693527175167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

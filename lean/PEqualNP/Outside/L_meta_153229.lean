import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153229 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914693384033621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

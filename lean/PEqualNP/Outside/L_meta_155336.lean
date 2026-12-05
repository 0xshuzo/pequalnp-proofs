import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913582837840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

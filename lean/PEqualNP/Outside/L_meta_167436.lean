import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

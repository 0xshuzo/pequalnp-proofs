import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153105 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709535475 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 4]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

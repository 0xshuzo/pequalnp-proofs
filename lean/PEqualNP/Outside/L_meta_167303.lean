import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167303 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073659001344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

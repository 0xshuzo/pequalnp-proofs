import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152665 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073440047023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

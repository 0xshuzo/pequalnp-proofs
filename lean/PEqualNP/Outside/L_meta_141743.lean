import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141743 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757414023679757516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149988 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709529838 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

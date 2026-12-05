import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148958 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550331 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

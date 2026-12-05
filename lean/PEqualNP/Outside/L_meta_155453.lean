import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073687203754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

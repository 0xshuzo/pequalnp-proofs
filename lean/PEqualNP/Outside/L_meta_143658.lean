import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143658 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900231682477260 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [13, 11]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

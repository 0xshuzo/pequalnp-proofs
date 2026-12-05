import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155154 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743021442564010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

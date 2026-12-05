import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166512 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441940234387778218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

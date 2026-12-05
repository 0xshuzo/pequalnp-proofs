import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369882640337530606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

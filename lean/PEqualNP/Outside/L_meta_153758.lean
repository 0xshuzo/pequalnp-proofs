import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153758 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918030148870138560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

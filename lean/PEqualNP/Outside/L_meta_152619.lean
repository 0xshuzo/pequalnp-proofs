import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152619 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038240901478088704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

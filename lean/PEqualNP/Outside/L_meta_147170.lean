import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147170 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1519120450739044352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

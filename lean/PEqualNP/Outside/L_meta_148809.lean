import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209552854268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

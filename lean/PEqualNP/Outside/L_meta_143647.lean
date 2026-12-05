import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143647 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073655876812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

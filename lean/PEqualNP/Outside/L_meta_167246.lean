import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167246 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9800114262121678848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

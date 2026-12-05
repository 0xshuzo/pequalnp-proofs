import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168268 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9910322199544760712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

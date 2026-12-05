import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171063 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12295012387869687808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel

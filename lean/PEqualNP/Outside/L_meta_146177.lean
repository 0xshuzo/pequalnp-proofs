import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146177 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1602183039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

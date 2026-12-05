import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68399514574061823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

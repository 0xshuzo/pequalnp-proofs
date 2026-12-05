import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146594 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305596718609072127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

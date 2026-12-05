import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740745109897215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

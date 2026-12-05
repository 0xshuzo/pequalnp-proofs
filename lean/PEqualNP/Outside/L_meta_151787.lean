import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151787 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650610926201598 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

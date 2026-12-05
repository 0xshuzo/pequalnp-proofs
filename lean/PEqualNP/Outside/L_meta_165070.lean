import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165070 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336673915122482 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

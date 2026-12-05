import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144549 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6870064585443336023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

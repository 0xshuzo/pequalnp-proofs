import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153490 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130476094701760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [2, 11]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156012 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130201204224000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

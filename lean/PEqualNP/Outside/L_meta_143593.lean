import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143593 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293840161020317695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

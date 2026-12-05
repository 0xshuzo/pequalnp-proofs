import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154871 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1424275580194655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

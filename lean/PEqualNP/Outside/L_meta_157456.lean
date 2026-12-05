import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157456 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152692802161684479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide

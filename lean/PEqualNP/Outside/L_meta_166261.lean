import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166261 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (52636627243093247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

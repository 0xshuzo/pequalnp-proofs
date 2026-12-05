import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161319 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48027398045696000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

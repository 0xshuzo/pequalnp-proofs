import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169598 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11586812739364585676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
